module

public import Proofs.ideal_norm_counting
public import Mathlib.NumberTheory.EulerProduct.ExpLog
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

@[expose] public section

namespace additive_combinatorics_sieve

open Filter Ideal NumberField UniqueFactorizationMonoid

variable (K : Type*) [Field K] [NumberField K]

theorem ring_of_integers_countable : Countable (𝓞 K) :=
  (Module.Free.chooseBasis ℤ (𝓞 K)).equivFun.toEquiv.injective.countable

theorem ideal_ring_of_integers_countable : Countable (Ideal (𝓞 K)) := by
  have := ring_of_integers_countable K
  refine Function.Surjective.countable
    (f := fun s : Finset (𝓞 K) ↦ Ideal.span (s : Set (𝓞 K))) fun I ↦ ?_
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  exact ⟨s, hs⟩

noncomputable def ideal_to_nat_injective_map : Ideal (𝓞 K) → ℕ :=
  (@exists_injective_nat _ (ideal_ring_of_integers_countable K)).choose

theorem ideal_to_nat_injective : Function.Injective (ideal_to_nat_injective_map K) :=
  (@exists_injective_nat _ (ideal_ring_of_integers_countable K)).choose_spec

noncomputable def ideal_to_prime (I : Ideal (𝓞 K)) : ℕ :=
  Nat.nth Nat.Prime (ideal_to_nat_injective_map K I)

theorem ideal_to_prime_injective : Function.Injective (ideal_to_prime K) :=
  (Nat.nth_injective Nat.infinite_setOfPred_prime).comp (ideal_to_nat_injective K)

theorem ideal_to_prime_is_prime (I : Ideal (𝓞 K)) : (ideal_to_prime K I).Prime :=
  Nat.prime_nth_prime _

noncomputable def ideal_normalized_prime_product (I : Ideal (𝓞 K)) : ℕ :=
  ((normalizedFactors I).map (ideal_to_prime K)).prod

omit [NumberField K] in
theorem ideal_ne_bot_implies_ne_zero {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : I ≠ 0 := by
  rwa [Ideal.zero_eq_bot]

theorem norm_ideal_mul {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (left_kernel_of_one_minus_eps : J ≠ ⊥) :
    ideal_normalized_prime_product K (I * J) = ideal_normalized_prime_product K I * ideal_normalized_prime_product K J := by
  simp [ideal_normalized_prime_product, normalizedFactors_mul (ideal_ne_bot_implies_ne_zero K hI) (ideal_ne_bot_implies_ne_zero K left_kernel_of_one_minus_eps)]

theorem norm_prime_ideal_eq_abs_norm {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    ideal_normalized_prime_product K P = ideal_to_prime K P := by
  simp [ideal_normalized_prime_product, normalizedFactors_irreducible (Ideal.prime_of_isPrime h0 hP).irreducible]

theorem norm_top_eq_one : ideal_normalized_prime_product K ⊤ = 1 := by
  simp [ideal_normalized_prime_product, ← Ideal.one_eq_top, normalizedFactors_one]

theorem normalized_factors_norm_ideal (I : Ideal (𝓞 K)) :
    normalizedFactors (ideal_normalized_prime_product K I) = (normalizedFactors I).map (ideal_to_prime K) :=
  normalizedFactors_prod_of_prime fun p hp ↦ by
    obtain ⟨P, -, rfl⟩ := Multiset.mem_map.1 hp
    exact (ideal_to_prime_is_prime K P).prime

theorem norm_ideal_injective : Function.Injective
    (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ ideal_normalized_prime_product K I.1) := by
  intro I J h
  have h1 := congrArg normalizedFactors h
  simp only [normalized_factors_norm_ideal] at h1
  have h2 := Multiset.map_injective (ideal_to_prime_injective K) h1
  refine Subtype.ext ?_
  rw [← associated_iff_eq.mp (prod_normalizedFactors (ideal_ne_bot_implies_ne_zero K I.2)),
    ← associated_iff_eq.mp (prod_normalizedFactors (ideal_ne_bot_implies_ne_zero K J.2)), h2]

open scoped Classical in
noncomputable def prime_ideal_zeta_factor (w : ℂ) (p : ℕ) : ℂ :=
  if h : ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, ideal_to_prime K P.1 = p then
    (absNorm h.choose.1 : ℂ) ^ (-w)
  else 0

theorem prime_ideal_zeta_factor_eval (w : ℂ) (P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}) :
    prime_ideal_zeta_factor K w (ideal_to_prime K P.1) = (absNorm P.1 : ℂ) ^ (-w) := by
  have h : ∃ Q : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, ideal_to_prime K Q.1 = ideal_to_prime K P.1 :=
    ⟨P, rfl⟩
  rw [prime_ideal_zeta_factor, dite_eq_left_of_eq_true (eq_true h), ideal_to_prime_injective K h.choose_spec]

theorem zeta_factor_nonzero_implies_prime_norm {w : ℂ} {p : ℕ} (h : prime_ideal_zeta_factor K w p ≠ 0) :
    ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, ideal_to_prime K P.1 = p := by
  by_contra hn
  exact h (by rw [prime_ideal_zeta_factor, dite_eq_right_of_eq_false (eq_false hn)])

noncomputable def dedekind_zeta_euler_factor (w : ℂ) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p k ↦ prime_ideal_zeta_factor K w p ^ k
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [mul_eq_zero, hm, hn, or_self, ↓reduceIte, Nat.factorization_mul hm hn]
    exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _

theorem zeta_euler_factor_at_prime (w : ℂ) {p : ℕ} (hp : p.Prime) :
    dedekind_zeta_euler_factor K w p = prime_ideal_zeta_factor K w p := by
  simp [dedekind_zeta_euler_factor, hp.ne_zero, hp.factorization]

noncomputable def ideal_abs_norm_pow_neg_w (w : ℂ) : Ideal (𝓞 K) →* ℂ where
  toFun I := (absNorm I : ℂ) ^ (-w)
  map_one' := by simp
  map_mul' I J := by simp [map_mul, Complex.natCast_mul_natCast_cpow]

theorem zeta_euler_factor_of_norm_ideal (w : ℂ) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    dedekind_zeta_euler_factor K w (ideal_normalized_prime_product K I) = (absNorm I : ℂ) ^ (-w) := by
  have h1 : (absNorm I : ℂ) ^ (-w) = ideal_abs_norm_pow_neg_w K w I := rfl
  conv_rhs => rw [h1, ← associated_iff_eq.mp (prod_normalizedFactors (ideal_ne_bot_implies_ne_zero K hI))]
  rw [ideal_normalized_prime_product, map_multiset_prod, map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun P hP ↦ ?_
  have hp := prime_of_normalized_factor P hP
  have h0 : P ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact hp.ne_zero
  simp only [Function.comp_apply]
  rw [zeta_euler_factor_at_prime K w (ideal_to_prime_is_prime K P),
    prime_ideal_zeta_factor_eval K w ⟨P, Ideal.isPrime_of_prime hp, h0⟩]
  rfl

theorem zeta_euler_factor_nonzero_implies_ideal_norm (w : ℂ) (n : ℕ) (hn : dedekind_zeta_euler_factor K w n ≠ 0) :
    ∃ I : {I : Ideal (𝓞 K) // I ≠ ⊥}, ideal_normalized_prime_product K I.1 = n := by
  induction n using Nat.recOnMul with
  | zero => exact absurd (map_zero _) hn
  | one => exact ⟨⟨⊤, top_ne_bot⟩, norm_top_eq_one K⟩
  | prime p hp =>
    obtain ⟨P, hP⟩ := zeta_factor_nonzero_implies_prime_norm K (zeta_euler_factor_at_prime K w hp ▸ hn)
    exact ⟨⟨P.1, P.2.2⟩, (norm_prime_ideal_eq_abs_norm K P.2.1 P.2.2).trans hP⟩
  | mul a b ha hb =>
    rw [map_mul, mul_ne_zero_iff] at hn
    obtain ⟨I, hI⟩ := ha hn.1
    obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hb hn.2
    refine ⟨⟨I.1 * J.1, fun h ↦ ?_⟩, ?_⟩
    · rcases Ideal.mul_eq_bot.mp h with h | h
      exacts [I.2 h, J.2 h]
    · rw [norm_ideal_mul K I.2 J.2, hI, left_kernel_of_one_minus_eps]

theorem zeta_euler_factor_vanishes_outside_ideal_norms (w : ℂ) (n : ℕ)
    (hn : n ∉ Set.range fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ ideal_normalized_prime_product K I.1) :
    dedekind_zeta_euler_factor K w n = 0 := by
  by_contra h
  obtain ⟨I, hI⟩ := zeta_euler_factor_nonzero_implies_ideal_norm K w n h
  exact hn ⟨I, hI⟩

theorem zeta_euler_factor_summable {w : ℂ} (hw : 1 < w.re) :
    Summable fun n ↦ ‖dedekind_zeta_euler_factor K w n‖ := by
  rw [← (norm_ideal_injective K).summable_iff fun n hn ↦ by
    rw [zeta_euler_factor_vanishes_outside_ideal_norms K w n hn, norm_zero]]
  refine (zeta_function_summable K hw).congr fun I ↦ ?_
  simp only [Function.comp_apply, zeta_euler_factor_of_norm_ideal K w I.2]
  rw [Complex.norm_natCast_cpow_of_pos (nonzero_ideal_positive_norm K I), Complex.neg_re]

theorem dedekind_zeta_euler_product_over_ideals (w : ℂ) :
    ∑' n, dedekind_zeta_euler_factor K w n = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, (absNorm I.1 : ℂ) ^ (-w) := by
  rw [← (norm_ideal_injective K).tsum_eq (f := fun n ↦ dedekind_zeta_euler_factor K w n) fun n hn ↦ by
    by_contra h
    exact hn (zeta_euler_factor_vanishes_outside_ideal_norms K w n h)]
  exact tsum_congr fun I ↦ zeta_euler_factor_of_norm_ideal K w I.2

theorem dedekind_zeta_log_euler_product (w : ℂ) :
    ∑' p : Nat.Primes, -Complex.log (1 - dedekind_zeta_euler_factor K w p) =
      ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
        -Complex.log (1 - (absNorm P.1 : ℂ) ^ (-w)) := by
  have hg : Function.Injective fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      (⟨ideal_to_prime K P.1, ideal_to_prime_is_prime K P.1⟩ : Nat.Primes) := fun P Q h ↦
    Subtype.ext (ideal_to_prime_injective K (congrArg Subtype.val h))
  refine Eq.trans (hg.tsum_eq (f := fun p : Nat.Primes ↦ -Complex.log (1 - dedekind_zeta_euler_factor K w p))
    fun p hp ↦ ?_).symm ?_
  rotate_left
  · refine tsum_congr fun P ↦ ?_
    simp only
    rw [zeta_euler_factor_at_prime K w (ideal_to_prime_is_prime K P.1), prime_ideal_zeta_factor_eval]
  · have h1 : prime_ideal_zeta_factor K w p ≠ 0 := by
      intro h
      apply hp
      simp only
      rw [zeta_euler_factor_at_prime K w p.2, h, sub_zero, Complex.log_one, neg_zero]
    obtain ⟨P, hP⟩ := zeta_factor_nonzero_implies_prime_norm K h1
    exact ⟨P, Subtype.ext hP⟩

theorem exp_log_sum_equals_dedekind_zeta {w : ℂ} (hw : 1 < w.re) :
    Complex.exp (∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
      -Complex.log (1 - (absNorm P.1 : ℂ) ^ (-w))) = dedekindZeta K w := by
  rw [← dedekind_zeta_log_euler_product K w,
    EulerProduct.exp_tsum_primes_log_eq_tsum (zeta_euler_factor_summable K hw), dedekind_zeta_euler_product_over_ideals K w,
    dedekind_zeta_eq_tsum K hw]

end additive_combinatorics_sieve
