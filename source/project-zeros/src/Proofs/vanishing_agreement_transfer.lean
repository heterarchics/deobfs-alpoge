import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.dedekind_zeta_functional_eq
import Proofs.dedekind_zeta_coefficients
import Proofs.ideal_norm_lseries
import Proofs.hecke_gamma_factor_differentiability

namespace invariant_function_structure.hecke_characters_and_lseries

open NumberField NumberField.InfinitePlace Complex Filter Topology

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem agreement_implies_vanishing_transfer (hhk : Hecke_functional_equation_and_growth) (c d : HeckeCharacter K) (a : Ideal (𝓞 K))
    (ha : a ≠ ⊥) (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → c.toFun p = d.toFun p)
    (hc : c.is_trivial) : d.is_trivial := by
  classical
  by_contra hd
  set T : Finset ℕ := (Ideal.absNorm (a * c.modulus)).primeFactors with ht_def
  have hT : ∀ ℓ ∈ T, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  have valuation_bound_submodule_2 : Ideal.absNorm (a * c.modulus) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact mul_ne_zero ha c.modulus_ne_bot
  have complex_sign_to_zmod2 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      (∀ ℓ ∈ T, ¬ ℓ ∣ Ideal.absNorm v.asIdeal) → d.toFun v.asIdeal = 1 := by
    intro v boolean_component_weight
    have hmax : v.asIdeal.IsMaximal := v.isMaximal
    have hnle : ¬ a * c.modulus ≤ v.asIdeal := by
      intro hle
      have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
      have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := by
        rw [Ne, Ideal.absNorm_eq_one_iff]
        exact v.isPrime.ne_top
      have hmem : (Ideal.absNorm v.asIdeal).minFac ∈ T :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne1, (Nat.minFac_dvd _).trans hdvd, valuation_bound_submodule_2⟩
      exact boolean_component_weight _ hmem (Nat.minFac_dvd _)
    have hna : ¬ a ≤ v.asIdeal := fun hle => hnle (Ideal.mul_le_left.trans hle)
    have hnm : ¬ c.modulus ≤ v.asIdeal := fun hle => hnle (Ideal.mul_le_right.trans hle)
    have hcop : IsCoprime v.asIdeal c.modulus :=
      Ideal.isCoprime_iff_sup_eq.mpr
        (hmax.out.2 _ (lt_of_le_of_ne le_sup_left fun e => hnm (le_sup_right.trans e.ge)))
    rw [← h v.asIdeal hmax hna]
    exact hc v.asIdeal v.ne_bot hcop
  have hvm : ∀ n : ℕ, (∀ ℓ ∈ T, ¬ ℓ ∣ n) → d.ideal_power_sum_complex n = (HeckeCharacter.stab_one K).ideal_power_sum_complex n := by
    intro n hn
    unfold HeckeCharacter.ideal_power_sum_complex
    refine finsum_congr fun v => Finset.sum_congr rfl fun k hk => ?_
    by_cases h_val_lt_one_4 : Ideal.absNorm v.asIdeal ^ k = n
    · have from_membership : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have boolean_component_weight : ∀ ℓ ∈ T, ¬ ℓ ∣ Ideal.absNorm v.asIdeal := fun ℓ hℓ hdvd =>
        hn ℓ hℓ (by rw [← h_val_lt_one_4]; exact dvd_pow hdvd (by omega))
      rw [if_pos h_val_lt_one_4, if_pos h_val_lt_one_4, complex_sign_to_zmod2 v boolean_component_weight]
      rfl
    · rw [if_neg h_val_lt_one_4, if_neg h_val_lt_one_4]
  obtain ⟨supported_submodule_probabilistic_independence_bounds_3, hAdd, -, normalized_cross_term⟩ := existence_nonvanishing_analytic_factor d T hT
  obtain ⟨A1, nilpotency_transfer, h_nonvanishing_4, hA1⟩ := existence_nonvanishing_analytic_factor (HeckeCharacter.stab_one K) T hT
  have h_finrank_le_s : ∀ s : ℂ, 1 < s.re → supported_submodule_probabilistic_independence_bounds_3 s * d.LSeries_2 s = A1 s * dedekindZeta K s := by
    intro s hs
    rw [normalized_cross_term s hs, ← HeckeCharacter.dirichlet_series_eq_dedekind_zeta (K := K) s, hA1 s hs]
    congr 2
    funext n
    by_cases hn : ∀ ℓ ∈ T, ¬ ℓ ∣ n
    · rw [if_pos hn, if_pos hn, hvm n hn]
    · rw [if_neg hn, if_neg hn]
  obtain ⟨f, hfd, hf⟩ := existence_differentiable_factorization hhk d
  have hf' : ∀ s : ℂ, 1 < s.re → f s = d.LSeries_2 s := fun s hs => by
    rw [hf s hs, if_neg hd, one_mul]
  have hcont : Continuous (fun x : ℝ => ((x : ℂ) - 1) * (supported_submodule_probabilistic_independence_bounds_3 x * f x)) :=
    (continuous_ofReal.sub continuous_const).mul
      ((hAdd.continuous.comp continuous_ofReal).mul (hfd.continuous.comp continuous_ofReal))
  have h0 : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * (supported_submodule_probabilistic_independence_bounds_3 x * f x)) (𝓝[>] 1) (𝓝 0) := by
    convert (hcont.tendsto 1).mono_left nhdsWithin_le_nhds using 2
    simp
  have h_tendsto_a1 : Tendsto (fun x : ℝ => A1 x) (𝓝[>] 1) (𝓝 (A1 1)) := by
    convert ((nilpotency_transfer.continuous.comp continuous_ofReal).tendsto 1).mono_left nhdsWithin_le_nhds
      using 2 <;> simp [Function.comp_def]
  have h1 : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * (supported_submodule_probabilistic_independence_bounds_3 x * f x)) (𝓝[>] 1)
      (𝓝 (A1 1 * (dedekindZeta_residue K : ℂ))) := by
    refine (h_tendsto_a1.mul (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 1 < (x : ℂ).re := by simpa using hx
    rw [hf' x hx', h_finrank_le_s x hx']
    ring
  have heq := tendsto_nhds_unique h0 h1
  exact mul_ne_zero (h_nonvanishing_4 1 (by simp)) (ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
    heq.symm

theorem agreement_iff_vanishing (hhk : Hecke_functional_equation_and_growth) {c d : HeckeCharacter K} (a : Ideal (𝓞 K))
    (ha : a ≠ ⊥) (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → c.toFun p = d.toFun p) :
    c.is_trivial ↔ d.is_trivial :=
  ⟨agreement_implies_vanishing_transfer hhk c d a ha h,
    agreement_implies_vanishing_transfer hhk d c a ha fun p hp hap => (h p hp hap).symm⟩

end

end invariant_function_structure.hecke_characters_and_lseries
