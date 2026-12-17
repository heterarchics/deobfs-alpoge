import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.good_factorization_zeta
import Proofs.ideal_norm_lseries
import Proofs.hecke_gamma_factor_differentiability
import Proofs.vanishing_agreement_transfer

namespace invariant_function_structure.hecke_characters_and_lseries

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem ideal_function_agreement_implies_property (hhk : Hecke_functional_equation_and_growth) {c d : HeckeCharacter K} (a : Ideal (𝓞 K))
    (ha : a ≠ ⊥) (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → c.toFun p = d.toFun p)
    {M : Type} [Field M] [NumberField M] (hd : has_good_factorization d M) : has_good_factorization c M := by
  obtain ⟨f, E, g, hf, hE, hg, hfeq, h_e4_nonzero, fiber_product_construction⟩ := hd
  set T : Finset ℕ := (Ideal.absNorm a).primeFactors with ht_def
  have hT : ∀ ℓ ∈ T, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  have norm_eq_a : Ideal.absNorm a ≠ 0 := fun h0 => ha (Ideal.absNorm_eq_zero_iff.mp h0)
  have hvm : ∀ n : ℕ, (∀ ℓ ∈ T, ¬ ℓ ∣ n) → c.ideal_power_sum_complex n = d.ideal_power_sum_complex n := by
    intro n hn
    unfold HeckeCharacter.ideal_power_sum_complex
    refine finsum_congr (fun v => Finset.sum_congr rfl (fun k hk => ?_))
    split_ifs with h_val_lt_one_4
    · have from_membership : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hnot : ¬ a ≤ v.asIdeal := by
        intro hle
        have hdvd : Ideal.absNorm v.asIdeal ∣ Ideal.absNorm a := Ideal.absNorm_dvd_absNorm_of_le hle
        have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := by
          intro h1
          exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
        obtain ⟨p, hp, h_selector_def⟩ := Nat.exists_prime_and_dvd hne1
        have hpT : p ∈ T := Nat.mem_primeFactors.mpr ⟨hp, h_selector_def.trans hdvd, norm_eq_a⟩
        apply hn p hpT
        rw [← h_val_lt_one_4]
        exact h_selector_def.trans (dvd_pow_self _ (by omega))
      rw [h v.asIdeal v.isMaximal hnot]
    · rfl
  obtain ⟨local_chart_independence_structure, h_chart_def, nonvanishing_factor, nonvanishing_factor_2⟩ := invariant_function_structure.hecke_characters_and_lseries.existence_nonvanishing_analytic_factor c T hT
  obtain ⟨supported_submodule_probabilistic_independence_bounds_3, normalized_cross_term, h_nonvanishing_2, analytic_factor_prop⟩ := invariant_function_structure.hecke_characters_and_lseries.existence_nonvanishing_analytic_factor d T hT
  have hS : (fun n : ℕ ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.ideal_power_sum_complex n / (Real.log n : ℂ) else 0) =
      (fun n : ℕ ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then d.ideal_power_sum_complex n / (Real.log n : ℂ) else 0) := by
    funext n
    split_ifs with hn
    · rw [hvm n hn]
    · rfl
  have a_jl_decomposition : ∀ s : ℂ, 1 < s.re → local_chart_independence_structure s * c.LSeries_2 s = supported_submodule_probabilistic_independence_bounds_3 s * d.LSeries_2 s := by
    intro s hs
    rw [nonvanishing_factor_2 s hs, analytic_factor_prop s hs, hS]
  have hP : c.is_trivial ↔ d.is_trivial := invariant_function_structure.hecke_characters_and_lseries.agreement_iff_vanishing hhk a ha h
  obtain ⟨lattice_relation_polynomial_family, hfc, h_diff_factorization⟩ := invariant_function_structure.hecke_characters_and_lseries.existence_differentiable_factorization hhk c
  classical
  refine ⟨lattice_relation_polynomial_family, fun s ↦ supported_submodule_probabilistic_independence_bounds_3 s * E s, fun s ↦ local_chart_independence_structure s * g s, hfc, normalized_cross_term.mul hE, h_chart_def.mul hg, h_diff_factorization, ?_, ?_⟩
  · intro s hs
    exact mul_ne_zero (h_nonvanishing_2 s hs) (h_e4_nonzero s hs)
  · intro s hs
    have hpr : (if c.is_trivial then s - 1 else 1) = (if d.is_trivial then s - 1 else 1) := by
      by_cases hc : c.is_trivial
      · simp [hc, hP.mp hc]
      · simp [hc, mt hP.mpr hc]
    have h1 := fiber_product_construction s hs
    have h2 := a_jl_decomposition s hs
    have h3 := h_diff_factorization s hs
    have h4 := hfeq s hs
    calc lattice_relation_polynomial_family s * (local_chart_independence_structure s * g s) = (if c.is_trivial then s - 1 else 1) * (local_chart_independence_structure s * c.LSeries_2 s) * g s := by
          rw [h3]; ring
      _ = (if d.is_trivial then s - 1 else 1) * (supported_submodule_probabilistic_independence_bounds_3 s * d.LSeries_2 s) * g s := by rw [hpr, h2]
      _ = supported_submodule_probabilistic_independence_bounds_3 s * (f s * g s) := by rw [h4]; ring
      _ = supported_submodule_probabilistic_independence_bounds_3 s * E s * ((s - 1) * dedekindZeta M s) := by rw [h1]; ring

end

end invariant_function_structure.hecke_characters_and_lseries
