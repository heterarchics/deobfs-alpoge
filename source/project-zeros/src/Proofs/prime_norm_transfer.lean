module

public import Proofs.artin_l_function_series
public import Proofs.height_spectrum_galois_sum
public import Proofs.height_one_ideal_norm
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

@[expose] public section

namespace spectral_character_approximation.galois_l_function.euler_product_convergence

open NumberField IsDedekindDomain

theorem comap_prime_ideal_uniqueness {K : Type} [Field K] [NumberField K] {w : HeightOneSpectrum (𝓞 K)}
    {v v' : HeightOneSpectrum (𝓞 ℚ)}
    (h : w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal)
    (h' : w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v'.asIdeal) : v = v' :=
  HeightOneSpectrum.ext (h.symm.trans h')

theorem norm_relation_comap_prime {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))
    (p : HeightOneSpectrum (𝓞 ℚ)) (h : w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal) :
    ∃ f : ℕ, 1 ≤ f ∧ Ideal.absNorm w.asIdeal = Ideal.absNorm p.asIdeal ^ f := by
  haveI : w.asIdeal.LiesOver p.asIdeal := ⟨h.symm⟩
  have hN := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal p.asIdeal p.isPrime p.ne_bot
  refine ⟨_, ?_, hN⟩
  rcases Nat.eq_zero_or_pos (p.asIdeal.inertiaDeg' w.asIdeal) with h0 | h0
  · have h2 := height_one_norm_bound w
    rw [hN, h0, pow_zero] at h2
    omega
  · exact h0

theorem power_equality_log_identity (a b j n : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a ^ (j + 1) = b ^ (n + 1))
    (x s : ℂ) :
    ((n + 1 : ℕ) : ℂ) * (x / ((j + 1 : ℕ) : ℂ)) * Complex.log (b : ℂ) *
        (b : ℂ) ^ (-(((n : ℂ) + 1) * s)) =
      x * Complex.log (a : ℂ) * (a : ℂ) ^ (-(((j : ℂ) + 1) * s)) := by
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
  have hj : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [Complex.cpow_def_of_ne_zero ha0, Complex.cpow_def_of_ne_zero corollary_Q]
  have exp_nilpotent_intertiner : Complex.log (b : ℂ) * (-(((n : ℂ) + 1) * s)) =
      Complex.log (a : ℂ) * (-(((j : ℂ) + 1) * s)) := by
    linear_combination s * nonvanishing_log_representation
  rw [exp_nilpotent_intertiner]
  push_cast
  have hla : Complex.log (a : ℂ) = ((n : ℂ) + 1) * Complex.log (b : ℂ) / ((j : ℂ) + 1) := by
    rw [eq_div_iff hj]
    linear_combination nonvanishing_log_representation
  rw [hla]
  field_simp

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

open scoped Classical in
theorem galois_hassum_transfer {K : Type} [Field K] [NumberField K] [Algebra K M] [IsGalois K M]
    (φ : Gal(M/K) → ℂ) (B : Set (HeightOneSpectrum (𝓞 ℚ))) {s t : ℂ}
    (ht : HasSum (fun composed_polynomial_evaluation : HeightOneSpectrum (𝓞 K) × ℕ =>
      if ∃ v ∈ B, composed_polynomial_evaluation.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal then
        averaged_galois_character_sum φ composed_polynomial_evaluation.1 (composed_polynomial_evaluation.2 + 1) * Complex.log (Ideal.absNorm composed_polynomial_evaluation.1.asIdeal : ℂ) *
          (Ideal.absNorm composed_polynomial_evaluation.1.asIdeal : ℂ) ^ (-(((composed_polynomial_evaluation.2 : ℂ) + 1) * s))
      else 0) t) :
    HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
      if vj.1 ∈ B then
        averaged_galois_character_sum (K := ℚ) (induced_function (decomposition_subgroup K M) (phi_eval_on_decomposition φ)) vj.1 (vj.2 + 1) *
          Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
          (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s))
      else 0) t := by
  rcases isEmpty_or_nonempty (HeightOneSpectrum (𝓞 ℚ)) with hE | kernel_nonzero_2
  · have h0 : t = 0 := by
      refine ht.unique ?_
      convert hasSum_zero with composed_polynomial_evaluation
      rw [if_neg]
      rintro ⟨v, _, _⟩
      exact hE.false v
    rw [h0]
    exact hasSum_empty
  let p0 : HeightOneSpectrum (𝓞 ℚ) := Classical.arbitrary _
  let π : HeightOneSpectrum (𝓞 K) × ℕ → HeightOneSpectrum (𝓞 ℚ) × ℕ := fun composed_polynomial_evaluation =>
    if h : ∃ v : HeightOneSpectrum (𝓞 ℚ), composed_polynomial_evaluation.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal
    then (h.choose, Nat.log (Ideal.absNorm h.choose.asIdeal) (Ideal.absNorm composed_polynomial_evaluation.1.asIdeal ^ (composed_polynomial_evaluation.2 + 1)) - 1)
    else (p0, 0)
  have key := ht.tsum_fiberwise π
  convert key using 1
  funext c
  obtain ⟨p, n⟩ := c
  dsimp only
  have hp2 : 2 ≤ Ideal.absNorm p.asIdeal := height_one_norm_bound p
  let F' : Set (HeightOneSpectrum (𝓞 K) × ℕ) := {b |
    b.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧
      Ideal.absNorm b.1.asIdeal ^ (b.2 + 1) = Ideal.absNorm p.asIdeal ^ (n + 1)}
  have etale_lifting_3 : ∀ b ∈ F', π b = (p, n) := by
    rintro ⟨w, j⟩ ⟨hwp, hN⟩
    have h : ∃ v : HeightOneSpectrum (𝓞 ℚ),
        w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal := ⟨p, hwp⟩
    have hc : h.choose = p := comap_prime_ideal_uniqueness h.choose_spec hwp
    simp only [π, dif_pos h, hc]
    rw [hN, Nat.log_pow (by omega)]
    simp
  have hB1 : ∀ b : HeightOneSpectrum (𝓞 K) × ℕ, π b = (p, n) → ∀ v : HeightOneSpectrum (𝓞 ℚ),
      b.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal → b ∈ F' := by
    rintro ⟨w, j⟩ hπ v boolean_component_weight
    have h : ∃ v : HeightOneSpectrum (𝓞 ℚ),
        w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal := ⟨v, boolean_component_weight⟩
    simp only [π, dif_pos h, Prod.mk.injEq] at hπ
    obtain ⟨hc, hn⟩ := hπ
    have hwp : w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal := by
      rw [← hc]
      exact h.choose_spec
    obtain ⟨f, hf1, hf⟩ := norm_relation_comap_prime w p hwp
    rw [hc, hf, ← pow_mul, Nat.log_pow (by omega)] at hn
    refine ⟨hwp, ?_⟩
    dsimp only
    rw [hf, ← pow_mul]
    congr 1
    have : 1 ≤ f * (j + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hfin : F'.Finite := by
    have hA := finite_fibers_under_comap (K := K) (Set.finite_singleton p)
    refine (hA.prod (Set.finite_Iio (n + 1))).subset ?_
    rintro ⟨w, j⟩ ⟨hwp, hN⟩
    refine ⟨⟨p, rfl, hwp⟩, ?_⟩
    obtain ⟨f, hf1, hf⟩ := norm_relation_comap_prime w p hwp
    dsimp only at hN
    rw [hf, ← pow_mul] at hN
    have := Nat.pow_right_injective hp2 hN
    simp only [Set.mem_Iio]
    nlinarith
  let T : HeightOneSpectrum (𝓞 K) × ℕ → ℂ := fun composed_polynomial_evaluation =>
    averaged_galois_character_sum φ composed_polynomial_evaluation.1 (composed_polynomial_evaluation.2 + 1) * Complex.log (Ideal.absNorm composed_polynomial_evaluation.1.asIdeal : ℂ) *
      (Ideal.absNorm composed_polynomial_evaluation.1.asIdeal : ℂ) ^ (-(((composed_polynomial_evaluation.2 : ℂ) + 1) * s))
  have hind : ∀ b : HeightOneSpectrum (𝓞 K) × ℕ,
      Set.indicator (π ⁻¹' {(p, n)}) (fun composed_polynomial_evaluation : HeightOneSpectrum (𝓞 K) × ℕ =>
        if ∃ v ∈ B, composed_polynomial_evaluation.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal then T composed_polynomial_evaluation else 0) b =
      Set.indicator F' (fun composed_polynomial_evaluation => if p ∈ B then T composed_polynomial_evaluation else 0) b := by
    intro b
    by_cases hb : b ∈ F'
    · have hbx_2 : b ∈ π ⁻¹' {(p, n)} := Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (etale_lifting_3 b hb))
      rw [Set.indicator_of_mem hbx_2, Set.indicator_of_mem hb]
      by_cases h_not_in_ball : p ∈ B
      · rw [if_pos ⟨p, h_not_in_ball, hb.1⟩, if_pos h_not_in_ball]
      · rw [if_neg h_not_in_ball, if_neg]
        rintro ⟨v, h_mu_prop, boolean_component_weight⟩
        rw [comap_prime_ideal_uniqueness boolean_component_weight hb.1] at h_mu_prop
        exact h_not_in_ball h_mu_prop
    · rw [Set.indicator_of_notMem hb]
      by_cases hbx_2 : b ∈ π ⁻¹' {(p, n)}
      · rw [Set.indicator_of_mem hbx_2, if_neg]
        rintro ⟨v, _, boolean_component_weight⟩
        exact hb (hB1 b hbx_2 v boolean_component_weight)
      · exact Set.indicator_of_notMem hbx_2 _
  symm
  refine ((tsum_subtype (π ⁻¹' {(p, n)}) (fun composed_polynomial_evaluation : HeightOneSpectrum (𝓞 K) × ℕ =>
    if ∃ v ∈ B, composed_polynomial_evaluation.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal then T composed_polynomial_evaluation else 0)).trans
    ((tsum_congr hind).trans ?_))
  rw [tsum_eq_finsum (hfin.subset Set.support_indicator_subset), ← finsum_mem_def]
  by_cases h_not_in_ball : p ∈ B
  swap
  · simp [h_not_in_ball]
  simp only [h_not_in_ball, if_true]
  have quadratic_form_real_part_nonnegativity : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hL := (div_eq_iff quadratic_form_real_part_nonnegativity).mp (height_spectrum_decomposition_galois_l_function φ p (n + 1) (by omega))
  rw [hL]
  have hbij : Set.BijOn (fun b : HeightOneSpectrum (𝓞 K) × ℕ => (b.1, b.2 + 1)) F'
      {vj : HeightOneSpectrum (𝓞 K) × ℕ | vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧
        1 ≤ vj.2 ∧ Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ (n + 1)} := by
    refine ⟨fun b hb => ⟨hb.1, Nat.le_add_left 1 b.2, hb.2⟩, fun b _ b' _ h => ?_,
      fun vj h_j_bound => ⟨(vj.1, vj.2 - 1), ⟨h_j_bound.1, ?_⟩, ?_⟩⟩
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by omega)
    · dsimp only
      rw [Nat.sub_add_cancel h_j_bound.2.1]
      exact h_j_bound.2.2
    · dsimp only
      rw [Nat.sub_add_cancel h_j_bound.2.1]
  have hasFDeriv_re_of_hasDerivAt : (∑ᶠ (vj : HeightOneSpectrum (𝓞 K) × ℕ)
        (_ : vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ vj.2 ∧
          Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ (n + 1)),
        averaged_galois_character_sum φ vj.1 vj.2 / (vj.2 : ℂ)) =
      ∑ᶠ b ∈ F', averaged_galois_character_sum φ b.1 (b.2 + 1) / ((b.2 + 1 : ℕ) : ℂ) :=
    (finsum_mem_eq_of_bijOn (fun b : HeightOneSpectrum (𝓞 K) × ℕ => (b.1, b.2 + 1)) hbij
      (fun b _ => rfl)).symm
  rw [hasFDeriv_re_of_hasDerivAt, finsum_mem_mul, finsum_mem_mul, finsum_mem_mul]
  refine finsum_mem_congr rfl (fun b hb => ?_)
  have log_height_bound := power_equality_log_identity (Ideal.absNorm b.1.asIdeal) (Ideal.absNorm p.asIdeal) b.2 n
    (height_one_norm_bound _) hp2 hb.2 (averaged_galois_character_sum φ b.1 (b.2 + 1)) s
  simp only [T]
  rw [← log_height_bound]
  ring

end spectral_character_approximation.galois_l_function.euler_product_convergence
