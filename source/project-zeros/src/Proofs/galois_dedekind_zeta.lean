module

public import Proofs.artin_l_function_series
public import Proofs.galois_spectrum_summability
public import Proofs.ideal_prime_countability
public import Proofs.prime_ideal_norm_bounds
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

namespace spectral_character_approximation.galois_l_function

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace spectrum_fiber_properties

theorem galois_finite_level_set (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    (prime_ideal_frobenius_condition_set (L := L) v j).Finite := by
  refine ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) v.asIdeal).prod
    Set.finite_univ).subset ?_
  rintro ⟨Q, g⟩ ⟨hQ, h_q_exists_5, -⟩
  exact ⟨⟨hQ, ⟨h_q_exists_5.symm⟩⟩, Set.mem_univ _⟩

theorem ring_of_integers_is_galois_invariant [IsGalois K L] :
    Algebra.IsInvariant (𝓞 K) (𝓞 L) Gal(L/K) := by
  refine ⟨fun b hb => ?_⟩
  have h_extra_35 := ((IsGalois.tfae (F := K) (E := L)).out 1 2).mp ‹IsGalois K L›
  have hfix : (b : L) ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(L/K)) := by
    rintro ⟨g, -⟩
    exact congrArg ((↑) : 𝓞 L → L) (hb g)
  rw [h_extra_35, IntermediateField.mem_bot] at hfix
  obtain ⟨k, hk⟩ := hfix
  have hki : IsIntegral ℤ k := by
    have hb' : IsIntegral ℤ (b : L) := b.2
    rw [← hk] at hb'
    exact isIntegral_algebraMap_iff.mp hb'
  refine ⟨⟨k, hki⟩, RingOfIntegers.ext ?_⟩
  rw [← hk]
  rfl

theorem height_one_spectrum_fiber_nonempty [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    (prime_ideal_frobenius_condition_set (L := L) v j).Nonempty := by
  haveI := ring_of_integers_is_galois_invariant (K := K) (L := L)
  haveI := Algebra.IsInvariant.isIntegral (𝓞 K) (𝓞 L) Gal(L/K)
  haveI := v.isMaximal
  obtain ⟨Q, h_q_maximal, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) v.asIdeal
    (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp
        (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))]
      exact bot_le)
  haveI := h_q_maximal
  have h_q_ne_bot : Q ≠ ⊥ := by
    rintro rfl
    apply v.ne_bot
    rw [← hQ]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))
  haveI : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q h_q_ne_bot
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
  have hq : Q.under (𝓞 K) = v.asIdeal := hQ
  have house_pow_le_pow_house : ∀ (n : ℕ) (y : 𝓞 L), Ideal.Quotient.mk Q ((σ ^ n) • y) =
      Ideal.Quotient.mk Q y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ n) := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      have h := hσ.mk_apply ((σ ^ n) • y)
      rw [hq] at h
      rw [pow_succ', mul_smul]
      change Ideal.Quotient.mk Q (MulSemiringAction.toAlgHom (𝓞 K) (𝓞 L) σ ((σ ^ n) • y)) = _
      rw [h, ih, ← pow_mul, pow_succ, mul_comm]
  refine ⟨(Q, σ ^ j), h_q_maximal.isPrime, hQ, fun y => ?_⟩
  rw [← Ideal.Quotient.eq, house_pow_le_pow_house, map_pow]

theorem galois_orbit_count_trivial_one [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    averaged_galois_character_sum (fun _ : Gal(L/K) => (1 : ℂ)) v j = 1 := by
  have hfin := galois_finite_level_set (L := L) v j
  have kernel_nonzero_2 := height_one_spectrum_fiber_nonempty (L := L) v j
  have hpos : 0 < (prime_ideal_frobenius_condition_set (L := L) v j).ncard := (Set.ncard_pos hfin).mpr kernel_nonzero_2
  unfold averaged_galois_character_sum
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Set.ncard_eq_toFinset_card _ hfin]
  exact div_self (Nat.cast_ne_zero.mpr hpos.ne')

theorem has_sum_log_one_minus_n_minus_s {N : ℕ} (hN : 2 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun j : ℕ => (N : ℂ) ^ (-(((j : ℂ) + 1) * s)) / ((j : ℂ) + 1))
      (-Complex.log (1 - (N : ℂ) ^ (-s))) := by
  have valuation_bound_submodule_2 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hz : ‖(N : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < N)) (by linarith)
  have h := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log hz)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero, div_zero,
    sub_zero] at h
  convert h using 2 with j
  push_cast
  rw [← Complex.cpow_nat_mul]
  push_cast
  ring_nf

end spectrum_fiber_properties

open spectrum_fiber_properties

theorem exp_of_galois_sum_equals_dedekind_zeta [IsGalois K L] {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (L_function_series (fun _ : Gal(L/K) => (1 : ℂ)) s) = dedekindZeta K s := by
  have hS := series_summable_for_re_gt_one (fun _ : Gal(L/K) => (1 : ℂ)) hs
  have opaque_X_property_from_group_data : ∀ v : HeightOneSpectrum (𝓞 K),
      ∑' j : ℕ, height_one_spectrum_term (fun _ : Gal(L/K) => (1 : ℂ)) s (v, j) =
        -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
    intro v
    refine Eq.trans ?_ (has_sum_log_one_minus_n_minus_s (additive_combinatorics_sieve.height_one_norm_bound K v.isPrime v.ne_bot) hs).tsum_eq
    refine tsum_congr fun j => ?_
    simp only [height_one_spectrum_term, galois_orbit_count_trivial_one, one_mul]
  let e : HeightOneSpectrum (𝓞 K) ≃ {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} :=
    { toFun := fun v => ⟨v.asIdeal, v.isPrime, v.ne_bot⟩
      invFun := fun P => ⟨P.1, P.2.1, P.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [L_function_series, hS.tsum_prod' (fun v => hS.prod_factor v), tsum_congr opaque_X_property_from_group_data,
    ← additive_combinatorics_sieve.exp_log_sum_equals_dedekind_zeta K hs,
    ← e.tsum_eq (fun P => -Complex.log (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s)))]
  rfl

end spectral_character_approximation.galois_l_function
