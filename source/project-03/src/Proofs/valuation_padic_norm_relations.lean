module
public import Proofs.galois_valuation_height
public import Proofs.galois_height_averaging
public import Proofs.padic_val_log_identity

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open bounded_height_framework.height_bound_implications.Core NumberField IsDedekindDomain

namespace valuation_padic_norm_relations

variable {L : Type} [Field L] [NumberField L]

theorem valuation_mul_brunn_minkowski_lattice (w : well_typed_assignment L) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : valuation_log_val w (a * b) = valuation_log_val w a + valuation_log_val w b := by
  unfold valuation_log_val
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hb)]
  ring

theorem valuation_additive_over_finset_prod {ι : Type} (w : well_typed_assignment L) (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, f i ≠ 0) :
    valuation_log_val w (∏ i ∈ s, f i) = ∑ i ∈ s, valuation_log_val w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valuation_log_val]
  | insert a s map_4 ih =>
    rw [Finset.prod_insert map_4, Finset.sum_insert map_4,
      valuation_mul_brunn_minkowski_lattice w (hf a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem coprime_valuation_zero {w : well_typed_assignment L} {q : ℕ} (hq : Over w q) {n : ℕ} (hn : ¬ q ∣ n) :
    valuation_log_val w (n : L) = 0 := by
  have hcop : IsCoprime (q : 𝓞 L) (n : 𝓞 L) := by
    have h := (Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq.1).2 hn)).map (Int.castRingHom (𝓞 L))
    simpa using h
  have hmem : (n : 𝓞 L) ∉ w.asIdeal := by
    intro h
    obtain ⟨u, v, huv⟩ := hcop
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (huv ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left u hq.2) (w.asIdeal.mul_mem_left v h)))
  have complex_sign_to_zmod2 : w.valuation L (n : L) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 hmem
  simp [valuation_log_val, complex_sign_to_zmod2]

theorem valuation_nat_eq_padic {w : well_typed_assignment L} {q : ℕ} (hq : Over w q) {n : ℕ} (hn : n ≠ 0) :
    valuation_log_val w (n : L) = padicValNat q n * valuation_log_val w (q : L) := by
  have : Fact q.Prime := ⟨hq.1⟩
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.1.ne_one
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero q)
  have zero_character_bounded_denominator : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have house_pow_le_pow_house : valuation_log_val w ((q : L) ^ k) = k * valuation_log_val w (q : L) := by
    unfold valuation_log_val
    rw [map_pow, WithZero.log_pow]
    simp
  rw [Nat.cast_mul, Nat.cast_pow, valuation_mul_brunn_minkowski_lattice w (pow_ne_zero k zero_character_bounded_denominator) (Nat.cast_ne_zero.2 hm0), house_pow_le_pow_house,
    coprime_valuation_zero hq hm, padicValNat.mul (pow_ne_zero k hq.1.ne_zero) hm0,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm]
  simp

theorem valuation_rat_eq_padic {w : well_typed_assignment L} {q : ℕ} (hq : Over w q) {r : ℚ} (hr : r ≠ 0) :
    valuation_log_val w (r : L) = padicValRat q r * valuation_log_val w (q : L) := by
  have hnum : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr)
  have habs : valuation_log_val w (r.num : L) = valuation_log_val w (r.num.natAbs : L) := by
    unfold valuation_log_val
    rcases Int.natAbs_eq r.num with h | h
    · rw [h]; simp
    · rw [h]; simp [Valuation.map_neg]
  have log_height_division_bound : valuation_log_val w (r : L) = valuation_log_val w (r.num : L) - valuation_log_val w (r.den : L) := by
    rw [Rat.cast_def]
    unfold valuation_log_val
    rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2 (Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hr)))
      ((Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 r.den_nz))]
    ring
  rw [log_height_division_bound, habs, valuation_nat_eq_padic hq hnum, valuation_nat_eq_padic hq r.den_nz, padicValRat, padicValInt]
  push_cast
  ring

theorem valuation_q_nonzero {w : well_typed_assignment L} {q : ℕ} (hq : Over w q) : valuation_log_val w (q : L) ≠ 0 := by
  have zero_character_bounded_denominator : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hq.2
  have nonvanishing_log_representation := (WithZero.log_lt_log ((Valuation.ne_zero_iff _).2 zero_character_bounded_denominator) one_ne_zero).2 hlt
  rw [WithZero.log_one] at nonvanishing_log_representation
  unfold valuation_log_val
  omega

variable [IsGalois ℚ L]

theorem sum_galois_val_eq_padic_norm {w : well_typed_assignment L} {q : ℕ} (hq : Over w q) {y : L} (hy : y ≠ 0) :
    ∑ᶠ g : L ≃ₐ[ℚ] L, normalized_valuation_ratio_core_diophantine_approximation w q (g y) = padicValRat q (Algebra.norm ℚ y) := by
  have hN : Algebra.norm ℚ y ≠ 0 := Algebra.norm_ne_zero_iff.2 hy
  have hsum : ∑ g : L ≃ₐ[ℚ] L, valuation_log_val w (g y) = padicValRat q (Algebra.norm ℚ y) * valuation_log_val w (q : L) := by
    rw [← valuation_additive_over_finset_prod w _ _ fun g _ => (map_ne_zero g).2 hy, ← Algebra.norm_eq_prod_automorphisms,
      eq_ratCast, valuation_rat_eq_padic hq hN]
  have kernel_nonzero : (valuation_log_val w (q : L) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (valuation_q_nonzero hq)
  rw [finsum_eq_sum_of_fintype]
  unfold normalized_valuation_ratio_core_diophantine_approximation
  rw [← Finset.sum_div, ← Int.cast_sum, hsum, Int.cast_mul, mul_div_cancel_right₀ _ kernel_nonzero]

theorem sum_primes_log_val_eq_log_norm (w : Nat.Primes → well_typed_assignment L) (hw : ∀ q : Nat.Primes, Over (w q) q) {y : L} (hy : y ≠ 0) :
    ∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, normalized_valuation_ratio_core_diophantine_approximation (w q) q (g y) * Real.log q =
      Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
  have hN : Algebra.norm ℚ y ≠ 0 := Algebra.norm_ne_zero_iff.2 hy
  have log_height_bound_2 : ∀ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, normalized_valuation_ratio_core_diophantine_approximation (w q) q (g y) * Real.log q =
      (padicValRat q (Algebra.norm ℚ y) : ℝ) * Real.log (q : ℕ) := by
    intro q
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul, ← finsum_eq_sum_of_fintype, sum_galois_val_eq_padic_norm (hw q) hy]
  have hfin : (Function.support fun q : Nat.Primes =>
      (padicValRat q (Algebra.norm ℚ y) : ℝ) * Real.log (q : ℕ)).Finite :=
    (filtered_submodule_main_theorem.padic_valuation_log_sum.primes_with_nonzero_padic_val_finite_padic_valuation_log_sum hN).subset fun q hq h => hq (by simp [h])
  have hsum := (filtered_submodule_main_theorem.padic_valuation_log_sum.log_abs_r_equals_sum_padic_val_log hN).tsum_eq
  rw [tsum_eq_finsum hfin] at hsum
  rw [finsum_congr log_height_bound_2, hsum]

theorem sum_galois_log_norm_eq_log_norm_rat (τ : L →+* ℂ) {y : L} (hy : y ≠ 0) :
    ∑ᶠ g : L ≃ₐ[ℚ] L, -Real.log ‖τ (g y)‖ = -Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
  rw [finsum_eq_sum_of_fintype, Finset.sum_neg_distrib,
    ← Real.log_prod fun g _ => norm_ne_zero_iff.2 ((map_ne_zero τ).2 ((map_ne_zero g).2 hy)),
    ← norm_prod, ← map_prod, ← Algebra.norm_eq_prod_automorphisms, eq_ratCast, map_ratCast,
    Complex.norm_ratCast]

end valuation_padic_norm_relations

open valuation_padic_norm_relations in
theorem averaged_height_vanishes_algebraic_height_bounds_5_4 : averaged_height_vanishes_algebraic_height_bounds_5_2 := by
  intro L _ _ _ w τ y hw hy
  unfold averaged_log_height_function
  simp only [id]
  rw [sum_primes_log_val_eq_log_norm w hw hy, sum_galois_log_norm_eq_log_norm_rat τ hy, add_neg_cancel, zero_div]

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
