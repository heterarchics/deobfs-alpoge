module
public import Proofs.field_sieve_approximation_2
public import Proofs.weighted_prime_exception

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace prime_norm_arithmetic_bounds

theorem sum_log_primes_le_log_m_prime_norm_arithmetic_bounds (T : Finset Nat.Primes) {m : ℕ} (hm : m ≠ 0)
    (hT : ∀ P ∈ T, (P : ℕ) ∣ m) : ∑ P ∈ T, Real.log (P : ℕ) ≤ Real.log m := by
  classical
  have H_product_rule : ∏ P ∈ T, (P : ℕ) ∣ m := by
    have h := Finset.prod_primes_dvd (s := T.map ⟨Subtype.val, Subtype.val_injective⟩) m
      (fun a ha => by
        obtain ⟨P, -, rfl⟩ := Finset.mem_map.1 ha
        exact P.2.prime)
      (fun a ha => by
        obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 ha
        exact hT P hP)
    calc ∏ P ∈ T, (P : ℕ) = ∏ p ∈ T.map ⟨Subtype.val, Subtype.val_injective⟩, p :=
          (Finset.prod_map T ⟨Subtype.val, Subtype.val_injective⟩ fun x => x).symm
      _ ∣ m := h
  have hle : ∏ P ∈ T, (P : ℕ) ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) H_product_rule
  have hpos : ∀ P ∈ T, ((P : ℕ) : ℝ) ≠ 0 := fun P _ => by exact_mod_cast P.2.ne_zero
  rw [← Real.log_prod hpos]
  apply Real.log_le_log
  · exact Finset.prod_pos fun P _ => by exact_mod_cast P.2.pos
  · exact_mod_cast hle

theorem nonunit_divisible_by_prime (P : Nat.Primes) (k : ℕ) (x : ZMod ((P : ℕ) ^ k)) (hx : ¬ IsUnit x) :
    (P : ℕ) ∣ x.val := by
  have : NeZero ((P : ℕ) ^ k) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime] at hx
  by_contra hd
  exact hx (Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd P.2).2 hd)))

theorem norm_bound_from_house {L : Type} [Field L] [NumberField L] {a : 𝓞 L} {Hn : ℝ} (hH : NumberField.house (a : L) ≤ Hn) :
    ((Algebra.norm ℤ a).natAbs : ℝ) ≤ Hn ^ Module.finrank ℚ L := by
  have hd : 0 < Module.finrank ℚ L := Module.finrank_pos
  have kernel_nonzero : Nonempty (L →+* ℂ) := by
    rw [← Fintype.card_pos_iff, NumberField.Embeddings.card]
    exact hd
  obtain ⟨σ⟩ := kernel_nonzero
  have h1 := NumberField.norm_norm_le_norm_mul_house_pow (a : L) σ
  have h2 : ‖σ (a : L)‖ ≤ NumberField.house (a : L) := NumberField.norm_embedding_le_house _ σ
  have h0 : 0 ≤ NumberField.house (a : L) := NumberField.house_nonneg _
  have h3 : ((Algebra.norm ℤ a).natAbs : ℝ) = ‖Algebra.norm ℚ (a : L)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast, Nat.cast_natAbs,
      Int.cast_abs]
  rw [h3]
  calc ‖Algebra.norm ℚ (a : L)‖ ≤ ‖σ (a : L)‖ * NumberField.house (a : L) ^ (Module.finrank ℚ L - 1) := h1
    _ ≤ NumberField.house (a : L) * NumberField.house (a : L) ^ (Module.finrank ℚ L - 1) := by gcongr
    _ = NumberField.house (a : L) ^ Module.finrank ℚ L := by
      rw [← pow_succ']
      congr 1
      omega
    _ ≤ Hn ^ Module.finrank ℚ L := by gcongr

end prime_norm_arithmetic_bounds

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

section h_section_18
variable {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative)
include hP

theorem reduction_congruence_equiv (n : ℕ) (a : 𝓞 L) : w.gamma_existence_2 P n a = w.ring_hom_map P hP n a := by
  simp [gamma_existence_2, hP]

theorem reduction_mul_multiplicative (n : ℕ) (a b : 𝓞 L) : w.gamma_existence_2 P n (a * b) = w.gamma_existence_2 P n a * w.gamma_existence_2 P n b := by
  rw [w.reduction_congruence_equiv hP, w.reduction_congruence_equiv hP, w.reduction_congruence_equiv hP, map_mul]

theorem reduction_preserves_one (n : ℕ) : w.gamma_existence_2 P n 1 = 1 := by
  rw [w.reduction_congruence_equiv hP, map_one]

theorem reduction_of_integer_cast (n : ℕ) (k : ℤ) : w.gamma_existence_2 P n (k : 𝓞 L) = (k : ZMod ((P : ℕ) ^ n)) := by
  rw [w.reduction_congruence_equiv hP, map_intCast]

theorem reduction_of_nat_cast (n k : ℕ) : w.gamma_existence_2 P n (k : 𝓞 L) = (k : ZMod ((P : ℕ) ^ n)) := by
  rw [w.reduction_congruence_equiv hP, map_natCast]

theorem reduction_compatible_with_projection {j n : ℕ} (hj : j ≤ n) (a : 𝓞 L) :
    ZMod.castHom (pow_dvd_pow (P : ℕ) hj) (ZMod ((P : ℕ) ^ j)) (w.gamma_existence_2 P n a) = w.gamma_existence_2 P j a := by
  rw [w.reduction_congruence_equiv hP, w.reduction_congruence_equiv hP]
  induction n, hj using Nat.le_induction with
  | base => rw [ZMod.castHom_apply, ZMod.cast_id]
  | succ m hjm ih =>
    have : NeZero ((P : ℕ) ^ (m + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have h1 : (P : ℕ) ^ j ∣ (P : ℕ) ^ m := pow_dvd_pow _ hjm
    have h2 : (P : ℕ) ^ m ∣ (P : ℕ) ^ (m + 1) := pow_dvd_pow _ (Nat.le_succ m)
    rw [← ZMod.castHom_comp h1 h2, RingHom.comp_apply, ZMod.castHom_apply (h := h2), ← ZMod.natCast_val,
      w.galois_approximation_bound P hP m a]
    exact ih

theorem basis_unit_mod_prime_power (β : L ≃ₐ[ℚ] L) (n : ℕ) : ∃ j, IsUnit (w.gamma_existence_2 P n (w.ext_galois_basis β j)) := by
  classical
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨j⟩ : Nonempty w.D := (w.ext_galois_basis β).index_nonempty
    apply kernel_nonzero j
    have : NeZero ((P : ℕ) ^ 0) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    rw [← ZMod.natCast_zmod_val (w.gamma_existence_2 P 0 (w.ext_galois_basis β j)), ZMod.isUnit_iff_coprime]
    exact (Nat.coprime_one_right _ : Nat.Coprime _ 1)
  · have key : ∀ j, w.gamma_existence_2 P 1 (w.ext_galois_basis β j) = 0 := by
      intro j
      have : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      rw [← w.reduction_compatible_with_projection hP (j := 1) hn, ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.natCast_eq_zero_iff,
        pow_one]
      exact prime_norm_arithmetic_bounds.nonunit_divisible_by_prime P n _ (kernel_nonzero j)
    have h1 : w.gamma_existence_2 P 1 (1 : 𝓞 L) = 0 := by
      rw [← (w.ext_galois_basis β).sum_repr 1, map_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [map_zsmul, key j, zsmul_zero]
    have : Fact (1 < (P : ℕ) ^ 1) := ⟨by rw [pow_one]; exact P.2.one_lt⟩
    exact one_ne_zero ((w.reduction_preserves_one hP 1).symm.trans h1)

theorem iota_vanishes_iff_vanishes (a : 𝓞 L) : w.ι P hP a = 0 ↔ w.gamma_existence_2 P 1 a = 0 := by
  have : NeZero ((P : ℕ) ^ 1) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  rw [w.iota_def P hP a, w.reduction_congruence_equiv hP, CharP.cast_eq_zero_iff (algebraic_closure_zmod P) (P : ℕ)]
  constructor
  · intro h
    have hlt : (w.ring_hom_map P hP 1 a).val < (P : ℕ) := by simpa using ZMod.val_lt (w.ring_hom_map P hP 1 a)
    exact (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt h hlt)
  · intro h
    simp [h]

theorem abs_norm_of_ker_eq_P : Ideal.absNorm (RingHom.ker (w.ring_hom_map P hP 1)) = (P : ℕ) := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective (w.ring_hom_map P hP 1))).toEquiv,
    Nat.card_zmod, pow_one]

theorem P_divides_algebra_norm {a : 𝓞 L} (h : w.gamma_existence_2 P 1 a = 0) : ((P : ℕ) : ℤ) ∣ Algebra.norm ℤ a := by
  have hmem : a ∈ RingHom.ker (w.ring_hom_map P hP 1) := by
    rw [RingHom.mem_ker, ← w.reduction_congruence_equiv hP]
    exact h
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hmem)
  rw [w.abs_norm_of_ker_eq_P hP, Ideal.absNorm_span_singleton] at hd
  exact Int.natCast_dvd.2 hd

end h_section_18

theorem nonvanishing_bound_field_sieve_construction {ω : prime_weight_structure} (hω : w.monotone_predicate_le ω) {a : 𝓞 L} (ha : a ≠ 0) {Hn : ℝ}
    (hH : NumberField.house (a : L) ≤ Hn) (h1 : 1 ≤ Hn) :
    ω.weight_exception_sum_bound ((Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ) fun P => ∀ hP : P ∈ w.multiplicative_submultiplicative, w.ι P hP a ≠ 0 := by
  classical
  unfold prime_weight_structure.weight_exception_sum_bound
  suffices key : ∀ T : Finset Nat.Primes, (∀ P ∈ T, P ∈ ω.S ∧ ¬ ∀ hP : P ∈ w.multiplicative_submultiplicative, w.ι P hP a ≠ 0) →
      ∑ P ∈ T, ω.w P ≤ (Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ by
    convert key (ω.S.filter fun P => ¬ ∀ hP : P ∈ w.multiplicative_submultiplicative, w.ι P hP a ≠ 0) fun P hP => Finset.mem_filter.1 hP
  intro T h_t_upper
  have valuation_bound_submodule_2 : (Algebra.norm ℤ a).natAbs ≠ 0 := by
    rw [Ne, Int.natAbs_eq_zero, Algebra.norm_eq_zero_iff]
    exact ha
  have hdvd : ∀ P ∈ T, (P : ℕ) ∣ (Algebra.norm ℤ a).natAbs := by
    intro P wronskian_vanishing_membership
    obtain ⟨-, ht_result⟩ := h_t_upper P wronskian_vanishing_membership
    push Not at ht_result
    obtain ⟨hP, h0⟩ := ht_result
    exact Int.natCast_dvd.1 (w.P_divides_algebra_norm hP ((w.iota_vanishes_iff_vanishes hP a).1 h0))
  have nonvanishing_log_representation := prime_norm_arithmetic_bounds.sum_log_primes_le_log_m_prime_norm_arithmetic_bounds T valuation_bound_submodule_2 hdvd
  have hcard : Fintype.card w.D = Module.finrank ℚ L := by
    rw [← Module.finrank_eq_card_basis w.ω, NumberField.RingOfIntegers.rank]
  have hpos : (0 : ℝ) < ((Algebra.norm ℤ a).natAbs : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero valuation_bound_submodule_2
  have log_bound_8 : Real.log ((Algebra.norm ℤ a).natAbs : ℝ) ≤ (Fintype.card w.D : ℝ) * Real.log Hn := by
    rw [hcard, ← Real.log_pow]
    exact Real.log_le_log hpos (prime_norm_arithmetic_bounds.norm_bound_from_house hH)
  calc ∑ P ∈ T, ω.w P ≤ ∑ P ∈ T, Real.log (P : ℕ) / ω.Λ :=
        Finset.sum_le_sum fun P hP => ω.schwarz_lemma_with_log_term P (h_t_upper P hP).1
    _ = (∑ P ∈ T, Real.log (P : ℕ)) / ω.Λ := by rw [Finset.sum_div]
    _ ≤ (Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ := by
      apply div_le_div_of_nonneg_right _ ω.h_lambda_positive.le
      exact nonvanishing_log_representation.trans log_bound_8

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
