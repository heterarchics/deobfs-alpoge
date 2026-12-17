module

public import Proofs.artin_l_function_series
public import Proofs.galois_spectrum_summability
public import Proofs.galois_level_set_finiteness
public import Proofs.height_one_prime_residue
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

@[expose] public section

namespace spectral_character_approximation.l_function_analytic.height_one_prime_norm_galois_lfunction

open NumberField IsDedekindDomain

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem height_one_absNorm_ge_two {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

theorem exists_phi_range_eq (w : HeightOneSpectrum (𝓞 E)) :
    ∃ v : HeightOneSpectrum (𝓞 F), w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal :=
  ⟨⟨w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)), Ideal.IsPrime.comap _,
    fun h => w.ne_bot (Ideal.eq_bot_of_under_eq_bot h)⟩, rfl⟩

theorem height_one_comap_unique {w : HeightOneSpectrum (𝓞 E)} {v v' : HeightOneSpectrum (𝓞 F)}
    (h : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal)
    (h' : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v'.asIdeal) : v = v' :=
  HeightOneSpectrum.ext (h.symm.trans h')

theorem height_one_norm_power_relation (w : HeightOneSpectrum (𝓞 E)) (v : HeightOneSpectrum (𝓞 F))
    (h : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal) :
    ∃ f : ℕ, 1 ≤ f ∧ Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ f := by
  haveI : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  have hN := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal v.asIdeal v.isPrime v.ne_bot
  refine ⟨_, ?_, hN⟩
  rcases Nat.eq_zero_or_pos (v.asIdeal.inertiaDeg' w.asIdeal) with h0 | h0
  · have h2 := height_one_absNorm_ge_two w
    rw [hN, h0, pow_zero] at h2
    omega
  · exact h0

theorem complex_power_eq_of_nat_power_eq (a b j n : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a ^ (j + 1) = b ^ (n + 1)) (s : ℂ) :
    (a : ℂ) ^ (-(((j : ℂ) + 1) * s)) = (b : ℂ) ^ (-(((n : ℂ) + 1) * s)) := by
  have hR : ((j : ℝ) + 1) * Real.log a = ((n : ℝ) + 1) * Real.log b := by
    have h := congrArg (fun m : ℕ => Real.log (m : ℝ)) hab
    simp only [Nat.cast_pow, Real.log_pow] at h
    push_cast at h
    exact h
  have nonvanishing_log_representation : ((j : ℂ) + 1) * Complex.log (a : ℂ) = ((n : ℂ) + 1) * Complex.log (b : ℂ) := by
    rw [← Complex.ofReal_natCast a, ← Complex.ofReal_natCast b,
      ← Complex.ofReal_log (Nat.cast_nonneg a), ← Complex.ofReal_log (Nat.cast_nonneg b)]
    exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) hR
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have corollary_Q : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  rw [Complex.cpow_def_of_ne_zero ha0, Complex.cpow_def_of_ne_zero corollary_Q]
  congr 1
  linear_combination (-s) * nonvanishing_log_representation

theorem trivial_weight_l_function_at_one (w : HeightOneSpectrum (𝓞 E)) (k : ℕ) :
    averaged_galois_character_sum (K := E) (L := E) (fun _ => (1 : ℂ)) w k = 1 := by
  have hfin := spectral_character_approximation.galois_l_function.galois_level_set_finiteness.galois_finite_level_set (K := E) (L := E) w k
  have kernel_nonzero_2 : (prime_ideal_frobenius_condition_set (K := E) (L := E) w k).Nonempty := by
    refine ⟨(w.asIdeal, 1), w.isPrime, ?_, fun y => ?_⟩
    · ext x
      rw [Ideal.mem_comap]
      dsimp only
      convert Iff.rfl using 2
      exact RingOfIntegers.ext (by first | rfl | simp)
    · dsimp only
      haveI := w.isMaximal
      haveI : Finite (𝓞 E ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
      letI : Fintype (𝓞 E ⧸ w.asIdeal) := Fintype.ofFinite _
      letI : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
      rw [one_smul, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, Nat.card_eq_fintype_card]
      exact sub_eq_zero.mpr (FiniteField.pow_card_pow (K := 𝓞 E ⧸ w.asIdeal) k (Ideal.Quotient.mk w.asIdeal y)).symm
  have hpos : 0 < (prime_ideal_frobenius_condition_set (K := E) (L := E) w k).ncard := (Set.ncard_pos hfin).mpr kernel_nonzero_2
  unfold averaged_galois_character_sum
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Set.ncard_eq_toFinset_card _ hfin]
  exact div_self (Nat.cast_ne_zero.mpr hpos.ne')

open scoped Classical in
theorem galois_weight_l_function_identity [IsGalois F E] {s : ℂ} (hs : 1 < s.re) :
    L_function_series (L := E) (fun x : Gal(E/F) => if x = 1 then (Module.finrank F E : ℂ) else 0) s =
      L_function_series (K := E) (L := E) (fun _ => (1 : ℂ)) s := by
  have ht := (spectral_character_approximation.galois_l_function.series_summable_for_re_gt_one (K := E) (L := E) (fun _ => (1 : ℂ)) hs).hasSum
  let below : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 F) := fun w =>
    (exists_phi_range_eq (F := F) w).choose
  have hbelow : ∀ w : HeightOneSpectrum (𝓞 E),
      w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = (below w).asIdeal :=
    fun w => (exists_phi_range_eq (F := F) w).choose_spec
  let π : HeightOneSpectrum (𝓞 E) × ℕ → HeightOneSpectrum (𝓞 F) × ℕ := fun torsion_implies_linear_action =>
    (below torsion_implies_linear_action.1,
      Nat.log (Ideal.absNorm (below torsion_implies_linear_action.1).asIdeal) (Ideal.absNorm torsion_implies_linear_action.1.asIdeal ^ (torsion_implies_linear_action.2 + 1)) - 1)
  have key := ht.tsum_fiberwise π
  have hR : L_function_series (K := E) (L := E) (fun _ => (1 : ℂ)) s =
      ∑' c, ∑' b : ↑(π ⁻¹' {c}), height_one_spectrum_term (K := E) (L := E) (fun _ => (1 : ℂ)) s b :=
    key.tsum_eq.symm
  rw [hR]
  unfold L_function_series
  refine tsum_congr fun c => ?_
  obtain ⟨v, n⟩ := c
  have global_presentation_existence_conjecture_trivial : 2 ≤ Ideal.absNorm v.asIdeal := height_one_absNorm_ge_two v
  have hv1 : 1 < Ideal.absNorm v.asIdeal := by omega
  let F' : Set (HeightOneSpectrum (𝓞 E) × ℕ) := {b |
    b.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧
      Ideal.absNorm b.1.asIdeal ^ (b.2 + 1) = Ideal.absNorm v.asIdeal ^ (n + 1)}
  have hB : π ⁻¹' {(v, n)} = F' := by
    ext ⟨w, k⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hπ
      simp only [π, Prod.mk.injEq] at hπ
      obtain ⟨hc, hn⟩ := hπ
      have hwv : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal := by
        rw [← hc]
        exact hbelow w
      obtain ⟨f, hf1, hf⟩ := height_one_norm_power_relation w v hwv
      rw [hc, hf, ← pow_mul, Nat.log_pow hv1] at hn
      refine ⟨hwv, ?_⟩
      show Ideal.absNorm w.asIdeal ^ (k + 1) = Ideal.absNorm v.asIdeal ^ (n + 1)
      rw [hf, ← pow_mul]
      congr 1
      have : 1 ≤ f * (k + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    · rintro ⟨hwv, hN⟩
      have hc : below w = v := height_one_comap_unique (hbelow w) hwv
      simp only [π, hc]
      rw [hN, Nat.log_pow hv1, Nat.add_sub_cancel]
  have hfin : F'.Finite := by
    refine ((spectral_character_approximation.galois_l_function.galois_level_set_finiteness.finite_fibers_under_comap E v).prod (Set.finite_Iio (n + 1))).subset ?_
    rintro ⟨w, k⟩ ⟨hwv, hN⟩
    refine ⟨hwv, ?_⟩
    obtain ⟨f, hf1, hf⟩ := height_one_norm_power_relation w v hwv
    dsimp only at hN
    rw [hf, ← pow_mul] at hN
    have := Nat.pow_right_injective global_presentation_existence_conjecture_trivial hN
    simp only [Set.mem_Iio]
    nlinarith
  rw [tsum_subtype, hB, tsum_eq_finsum (hfin.subset Set.support_indicator_subset),
    ← finsum_mem_def]
  have hL : height_one_spectrum_term (L := E) (fun x : Gal(E/F) => if x = 1 then (Module.finrank F E : ℂ) else 0)
      s (v, n) =
      (averaged_galois_character_sum (L := E) (fun x : Gal(E/F) => if x = 1 then (Module.finrank F E : ℂ) else 0) v
        (n + 1) / ((n + 1 : ℕ) : ℂ)) *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-(((n : ℂ) + 1) * s)) := by
    simp only [height_one_spectrum_term]
    push_cast
    ring
  rw [hL, spectral_character_approximation.l_function_analytic.height_one_prime_residue_frobenius.galois_zeta_sum_identity v (n + 1) (by omega)]
  have hbij : Set.BijOn (fun b : HeightOneSpectrum (𝓞 E) × ℕ => (b.1, b.2 + 1)) F'
      {torsion_implies_linear_action : HeightOneSpectrum (𝓞 E) × ℕ | torsion_implies_linear_action.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧
        1 ≤ torsion_implies_linear_action.2 ∧ Ideal.absNorm torsion_implies_linear_action.1.asIdeal ^ torsion_implies_linear_action.2 = Ideal.absNorm v.asIdeal ^ (n + 1)} := by
    refine ⟨fun b hb => ⟨hb.1, Nat.le_add_left 1 b.2, hb.2⟩, fun b _ b' _ h => ?_,
      fun torsion_implies_linear_action hwk => ⟨(torsion_implies_linear_action.1, torsion_implies_linear_action.2 - 1), ⟨hwk.1, ?_⟩, ?_⟩⟩
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by omega)
    · dsimp only
      rw [Nat.sub_add_cancel hwk.2.1]
      exact hwk.2.2
    · dsimp only
      rw [Nat.sub_add_cancel hwk.2.1]
  have hasFDeriv_re_of_hasDerivAt : (∑ᶠ (torsion_implies_linear_action : HeightOneSpectrum (𝓞 E) × ℕ)
        (_ : torsion_implies_linear_action.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ torsion_implies_linear_action.2 ∧
          Ideal.absNorm torsion_implies_linear_action.1.asIdeal ^ torsion_implies_linear_action.2 = Ideal.absNorm v.asIdeal ^ (n + 1)),
        (1 : ℂ) / (torsion_implies_linear_action.2 : ℂ)) =
      ∑ᶠ b ∈ F', (1 : ℂ) / ((b.2 + 1 : ℕ) : ℂ) :=
    (finsum_mem_eq_of_bijOn (fun b : HeightOneSpectrum (𝓞 E) × ℕ => (b.1, b.2 + 1)) hbij
      (fun b _ => rfl)).symm
  rw [hasFDeriv_re_of_hasDerivAt, finsum_mem_mul]
  refine finsum_mem_congr rfl (fun b hb => ?_)
  have hc := complex_power_eq_of_nat_power_eq (Ideal.absNorm b.1.asIdeal) (Ideal.absNorm v.asIdeal) b.2 n
    (height_one_absNorm_ge_two _) global_presentation_existence_conjecture_trivial hb.2 s
  simp only [height_one_spectrum_term, trivial_weight_l_function_at_one]
  rw [hc]
  push_cast
  ring

end spectral_character_approximation.l_function_analytic.height_one_prime_norm_galois_lfunction
