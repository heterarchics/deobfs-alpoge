module

public import Proofs.artin_l_function_series
public import Proofs.height_spectrum_galois_sum
public import Proofs.galois_spectrum_summability

@[expose] public section

namespace spectral_character_approximation.galois_l_function

open NumberField IsDedekindDomain

noncomputable section

private lemma height_one_norm_bound {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

private lemma complex_power_neg_exponent_eq {a b k n : ℕ} (h : a ^ k = b ^ n) (s : ℂ) :
    (a : ℂ) ^ (-((k : ℂ) * s)) = (b : ℂ) ^ (-((n : ℂ) * s)) := by
  rw [← mul_neg, ← mul_neg, Complex.natCast_cpow_natCast_mul, Complex.natCast_cpow_natCast_mul]
  congr 1
  exact_mod_cast h

variable {K : Type} [Field K] [NumberField K]

private lemma comap_height_one_nontrivial (v : HeightOneSpectrum (𝓞 K)) :
    v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) ≠ ⊥ := by
  obtain ⟨x, hxv, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  exact Ideal.comap_ne_bot_of_integral_mem hx0 hxv
    (IsIntegral.tower_top (R := ℤ) (RingOfIntegers.isIntegral x))

private def congr_ae_exp (v : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 ℚ) :=
  ⟨v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)), by haveI := v.isPrime; infer_instance,
    comap_height_one_nontrivial v⟩

private lemma norm_power_relation (v : HeightOneSpectrum (𝓞 K)) :
    ∃ f : ℕ, 1 ≤ f ∧ Ideal.absNorm v.asIdeal = Ideal.absNorm (congr_ae_exp v).asIdeal ^ f := by
  haveI : Module.Finite (𝓞 ℚ) (𝓞 K) := Module.Finite.of_restrictScalars_finite ℤ _ _
  haveI : v.asIdeal.LiesOver (congr_ae_exp v).asIdeal := ⟨rfl⟩
  haveI := v.isPrime
  have e := Ideal.absNorm_pow_inertiaDeg (congr_ae_exp v).asIdeal v.asIdeal
  refine ⟨v.asIdeal.inertiaDeg (𝓞 ℚ), ?_, e.symm⟩
  by_contra hf
  have h0 : v.asIdeal.inertiaDeg (𝓞 ℚ) = 0 := by omega
  rw [h0, pow_zero] at e
  have := height_one_norm_bound v
  omega

private def norm_exponent (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  (norm_power_relation v).choose

private def pair_map_galois_l_function (vj : HeightOneSpectrum (𝓞 K) × ℕ) : HeightOneSpectrum (𝓞 ℚ) × ℕ :=
  (congr_ae_exp vj.1, norm_exponent vj.1 * (vj.2 + 1) - 1)

private lemma pair_map_char (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) (p : HeightOneSpectrum (𝓞 ℚ))
    (m : ℕ) : pair_map_galois_l_function (v, j) = (p, m) ↔
      v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ j + 1 ∧
        Ideal.absNorm v.asIdeal ^ (j + 1) = Ideal.absNorm p.asIdeal ^ (m + 1) := by
  obtain ⟨h1, h2⟩ := (norm_power_relation v).choose_spec
  have hpos : 1 ≤ norm_exponent v * (j + 1) := Nat.one_le_iff_ne_zero.mpr (by unfold norm_exponent; positivity)
  show (congr_ae_exp v, norm_exponent v * (j + 1) - 1) = (p, m) ↔ _
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl⟩
    refine ⟨rfl, by omega, ?_⟩
    rw [Nat.sub_add_cancel hpos, h2, ← pow_mul]
    rfl
  · rintro ⟨hc, -, house_pow_le_pow_house⟩
    have hp : congr_ae_exp v = p := HeightOneSpectrum.ext hc
    subst hp
    refine ⟨rfl, ?_⟩
    rw [h2, ← pow_mul] at house_pow_le_pow_house
    have := Nat.pow_right_injective (height_one_norm_bound (congr_ae_exp v)) house_pow_le_pow_house
    change norm_exponent v * (j + 1) = m + 1 at this
    rw [this, Nat.add_sub_cancel]

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem artin_l_function_galois_invariance [Algebra K M] [IsGalois K M]
    (φ : Gal(M/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    L_function_series (K := ℚ) (induced_function (decomposition_subgroup K M) (phi_eval_on_decomposition φ)) s = L_function_series φ s := by
  have key : ∀ c : HeightOneSpectrum (𝓞 ℚ) × ℕ,
      ∑' b : pair_map_galois_l_function (K := K) ⁻¹' {c}, height_one_spectrum_term φ s (b : HeightOneSpectrum (𝓞 K) × ℕ) =
        height_one_spectrum_term (induced_function (decomposition_subgroup K M) (phi_eval_on_decomposition φ)) s c := by
    rintro ⟨p, m⟩
    have hmem : ∀ b : HeightOneSpectrum (𝓞 K) × ℕ, b ∈ pair_map_galois_l_function (K := K) ⁻¹' {(p, m)} ↔
        b.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ b.2 + 1 ∧
          Ideal.absNorm b.1.asIdeal ^ (b.2 + 1) = Ideal.absNorm p.asIdeal ^ (m + 1) := by
      rintro ⟨v, j⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff]
      exact pair_map_char v j p m
    have hfin : (pair_map_galois_l_function (K := K) ⁻¹' {(p, m)} : Set (HeightOneSpectrum (𝓞 K) × ℕ)).Finite := by
      refine (((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K)
        (Ideal.absNorm p.asIdeal ^ (m + 1))).preimage
          (fun a _ b _ h => HeightOneSpectrum.ext h)).prod
            (Set.finite_Iic (Ideal.absNorm p.asIdeal ^ (m + 1)))).subset ?_
      rintro ⟨v, j⟩ hb
      obtain ⟨-, -, house_pow_le_pow_house⟩ := (hmem (v, j)).mp hb
      have h2 := height_one_norm_bound v
      refine Set.mem_prod.mpr ⟨?_, ?_⟩
      · show Ideal.absNorm v.asIdeal ≤ _
        rw [← house_pow_le_pow_house]
        exact Nat.le_self_pow (by omega) _
      · show j ≤ _
        rw [← house_pow_le_pow_house]
        have hj : j + 1 ≤ 2 ^ (j + 1) := by
          first
            | exact (Nat.lt_two_pow_self).le
            | exact (Nat.lt_two_pow_self (j + 1)).le
        calc j ≤ j + 1 := by omega
          _ ≤ 2 ^ (j + 1) := hj
          _ ≤ _ := Nat.pow_le_pow_left h2 _
    have log_height_bound : ∀ b : (pair_map_galois_l_function (K := K) ⁻¹' {(p, m)} : Set (HeightOneSpectrum (𝓞 K) × ℕ)),
        height_one_spectrum_term φ s b.1 = averaged_galois_character_sum φ b.1.1 (b.1.2 + 1) / ((b.1.2 + 1 : ℕ) : ℂ) *
          (Ideal.absNorm p.asIdeal : ℂ) ^ (-(((m : ℂ) + 1) * s)) := by
      rintro ⟨⟨v, j⟩, hb⟩
      obtain ⟨-, -, house_pow_le_pow_house⟩ := (hmem (v, j)).mp hb
      have hc := complex_power_neg_exponent_eq house_pow_le_pow_house s
      push_cast at hc
      simp only [height_one_spectrum_term]
      rw [hc]
      push_cast
      ring
    have hS : {vj : HeightOneSpectrum (𝓞 K) × ℕ |
        vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ vj.2 ∧
          Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ (m + 1)} =
        (fun b : HeightOneSpectrum (𝓞 K) × ℕ => (b.1, b.2 + 1)) '' (pair_map_galois_l_function (K := K) ⁻¹' {(p, m)}) := by
      ext ⟨v, j⟩
      constructor
      · rintro ⟨hc, hj, house_pow_le_pow_house⟩
        refine ⟨(v, j - 1), (hmem (v, j - 1)).mpr ⟨hc, by omega, ?_⟩, ?_⟩
        · rw [Nat.sub_add_cancel hj]
          exact house_pow_le_pow_house
        · simp only [Prod.mk.injEq, true_and]
          omega
      · rintro ⟨⟨w, i⟩, hb, he⟩
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact (hmem (w, i)).mp hb
    have hinj : Function.Injective (fun b : HeightOneSpectrum (𝓞 K) × ℕ => (b.1, b.2 + 1)) := by
      rintro ⟨a, i⟩ ⟨b, k⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [Prod.mk.injEq, true_and]
      omega
    have h1 : ∑' b : (pair_map_galois_l_function (K := K) ⁻¹' {(p, m)} : Set (HeightOneSpectrum (𝓞 K) × ℕ)),
        averaged_galois_character_sum φ b.1.1 (b.1.2 + 1) / ((b.1.2 + 1 : ℕ) : ℂ) =
        ∑ᶠ b ∈ (pair_map_galois_l_function (K := K) ⁻¹' {(p, m)} : Set (HeightOneSpectrum (𝓞 K) × ℕ)),
          averaged_galois_character_sum φ b.1 (b.2 + 1) / ((b.2 + 1 : ℕ) : ℂ) := by
      rw [tsum_subtype (pair_map_galois_l_function (K := K) ⁻¹' {(p, m)})
        (fun b : HeightOneSpectrum (𝓞 K) × ℕ => averaged_galois_character_sum φ b.1 (b.2 + 1) / ((b.2 + 1 : ℕ) : ℂ)),
        tsum_eq_finsum (hfin.subset (Set.support_indicator_subset)), finsum_mem_def]
    have h2 : ∑ᶠ b ∈ (pair_map_galois_l_function (K := K) ⁻¹' {(p, m)} : Set (HeightOneSpectrum (𝓞 K) × ℕ)),
          averaged_galois_character_sum φ b.1 (b.2 + 1) / ((b.2 + 1 : ℕ) : ℂ) =
        ∑ᶠ vj ∈ (fun b : HeightOneSpectrum (𝓞 K) × ℕ => (b.1, b.2 + 1)) ''
          (pair_map_galois_l_function (K := K) ⁻¹' {(p, m)}), averaged_galois_character_sum φ vj.1 vj.2 / (vj.2 : ℂ) :=
      (finsum_mem_image (f := fun vj : HeightOneSpectrum (𝓞 K) × ℕ =>
        averaged_galois_character_sum φ vj.1 vj.2 / (vj.2 : ℂ)) hinj.injOn).symm
    have hloc := height_spectrum_decomposition_galois_l_function φ p (m + 1) (by omega)
    rw [tsum_congr log_height_bound, tsum_mul_right, h1, h2, ← hS]
    change (∑ᶠ (vj : HeightOneSpectrum (𝓞 K) × ℕ)
        (_ : vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ vj.2 ∧
          Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ (m + 1)),
        averaged_galois_character_sum φ vj.1 vj.2 / (vj.2 : ℂ)) * _ = _
    rw [← hloc]
    simp only [height_one_spectrum_term]
    push_cast
    ring
  have last_component_7 := (series_summable_for_re_gt_one φ hs).hasSum.tsum_fiberwise pair_map_galois_l_function
  rw [show (fun c => ∑' b : pair_map_galois_l_function (K := K) ⁻¹' {c}, height_one_spectrum_term φ s (b : HeightOneSpectrum (𝓞 K) × ℕ)) =
    height_one_spectrum_term (induced_function (decomposition_subgroup K M) (phi_eval_on_decomposition φ)) s from funext key] at last_component_7
  exact last_component_7.tsum_eq

end

end spectral_character_approximation.galois_l_function
