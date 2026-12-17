module
public import Proofs.derivation_approximation_main

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.valuation_transfer_main

private lemma factorization_zero_outside_prime_factors_factorization_log {m p : ℕ} (h : p ∉ m.primeFactors) : m.factorization p = 0 :=
  Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])

private lemma log_from_factorization_sum {m : ℕ} {S : Finset ℕ} (hS : m.primeFactors ⊆ S) :
    ∑ p ∈ S, (m.factorization p : ℝ) * Real.log p = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  exact (Finset.sum_subset hS fun p _ hp => by simp [factorization_zero_outside_prime_factors_factorization_log hp]).symm

private lemma log_p_adic_valuation_of_rational (q : Nat.Primes) {x : ℚ} (hx : x ≠ 0) :
    Real.log (weighted_norm_adelic_transcendence_setup (some q) x) =
      ((x.den.factorization q : ℝ) - (x.num.natAbs.factorization q : ℝ)) * Real.log (q : ℕ) := by
  have hq : (q : ℕ).Prime := q.2
  simp only [weighted_norm_adelic_transcendence_setup, Option.elim]
  rw [padicNorm.eq_zpow_of_nonzero hx, Rat.cast_zpow, Rat.cast_natCast, Real.log_zpow, padicValRat_def,
    Nat.factorization_def _ hq, Nat.factorization_def _ hq]
  simp only [padicValInt]
  push_cast
  simp only [padicValRat.of_nat, Int.cast_natCast]
  ring

end bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.valuation_transfer_main

namespace bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
open valuation_transfer_main

theorem product_formula_axioms_instance_derivation_approximation_main : product_formula_axiom := by
  refine ⟨fun w x => ?_, fun q => ?_, fun x hx => ?_⟩
  · cases w with
    | none => simp [eval_sparse_power_series, weighted_norm_adelic_transcendence_setup]
    | some q => simp [eval_sparse_power_series, weighted_norm_adelic_transcendence_setup]
  · haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    intro a b
    simp only [eval_sparse_power_series, Option.elim, Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast padicNorm.nonarchimedean
  · set n := x.num.natAbs with n_def
    set d := x.den with d_finrank
    have hn : n ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hx)
    have hd : d ≠ 0 := x.den_nz
    have hnd : n * d ≠ 0 := mul_ne_zero hn hd
    set S := (n * d).primeFactors with h_s_def_2
    set T : Finset Nat.Primes := S.subtype Nat.Prime with newton_map
    have hnS : n.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_right n d) hnd
    have h_sum_in_span : d.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_left d n) hnd
    set g : ℕ → ℝ := fun p => ((d.factorization p : ℝ) - (n.factorization p : ℝ)) * Real.log p with def_g_def
    have hsome : ∀ q : Nat.Primes, Real.log (weighted_norm_adelic_transcendence_setup (some q) x) = g q := fun q => log_p_adic_valuation_of_rational q hx
    have finrank_eq_2 : Real.log (weighted_norm_adelic_transcendence_setup none x) = Real.log n - Real.log d := by
      have hcast : (x : ℝ) = (x.num : ℝ) / (x.den : ℝ) := Rat.cast_def x
      have hnum : (x.num : ℝ) ≠ 0 := Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hx)
      have hden : (x.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
      have habs : (n : ℝ) = |(x.num : ℝ)| := by rw [n_def, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      simp only [weighted_norm_adelic_transcendence_setup, Option.elim, Real.log_abs]
      rw [hcast, Real.log_div hnum hden, habs, Real.log_abs]
    have sum_eq_over_sets : ∀ h : ℕ → ℝ, ∑ q ∈ T, h q = ∑ p ∈ S, h p := fun h => by
      rw [newton_map]
      exact Finset.sum_subtype_of_mem h fun p hp => Nat.prime_of_mem_primeFactors hp
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ p ∉ S, g p = 0 := fun p hp => by
      simp [def_g_def, factorization_zero_outside_prime_factors_factorization_log (fun h => hp (hnS h)),
        factorization_zero_outside_prime_factors_factorization_log (fun h => hp (h_sum_in_span h))]
    have hsupp : (Function.support fun w => Real.log (weighted_norm_adelic_transcendence_setup w x)) ⊆ ↑(Finset.insertNone T) := by
      intro w hw
      cases w with
      | none => simp
      | some q =>
        rw [Finset.mem_coe, Finset.some_mem_insertNone, newton_map]
        exact Finset.mem_subtype.mpr (by_contra fun h => hw ((hsome q).trans (house_zero_eq_zero_house_function_and_theta_polynomials q h)))
    have support_subset_insert : (Function.support fun w => |Real.log (weighted_norm_adelic_transcendence_setup w x)|) ⊆ ↑(Finset.insertNone T) := fun w hw =>
      hsupp (by simpa [Function.mem_support] using hw)
    refine ⟨(Finset.insertNone T).finite_toSet.subset hsupp, ?_, ?_⟩
    · rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_insertNone, finrank_eq_2]
      simp_rw [hsome]
      rw [sum_eq_over_sets g, def_g_def]
      simp only [sub_mul, Finset.sum_sub_distrib, log_from_factorization_sum hnS, log_from_factorization_sum h_sum_in_span]
      ring
    · rw [finsum_eq_sum_of_support_subset _ support_subset_insert, Finset.sum_insertNone, finrank_eq_2]
      simp_rw [hsome]
      rw [sum_eq_over_sets fun p => |g p|]
      have hbound : ∑ p ∈ S, |g p| ≤ Real.log d + Real.log n := by
        rw [← log_from_factorization_sum h_sum_in_span, ← log_from_factorization_sum hnS, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p _ => ?_
        have hL : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
        have ha : (0 : ℝ) ≤ d.factorization p := Nat.cast_nonneg _
        have hb : (0 : ℝ) ≤ n.factorization p := Nat.cast_nonneg _
        rw [def_g_def, abs_mul, abs_of_nonneg hL, ← add_mul]
        exact mul_le_mul_of_nonneg_right (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩) hL
      have h_approx_bound_12 : diophantine_approximation_height_bounds.ht x = Real.log (max (n : ℝ) (d : ℝ)) := by
        rw [n_def, d_finrank, diophantine_approximation_height_bounds.ht, Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max,
          Nat.cast_max]
      have hn1 : Real.log n ≤ diophantine_approximation_height_bounds.ht x := by
        rw [h_approx_bound_12]
        exact Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)) (le_max_left _ _)
      have moller_column_decomposition : Real.log d ≤ diophantine_approximation_height_bounds.ht x := by
        rw [h_approx_bound_12]
        exact Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)) (le_max_right _ _)
      rcases abs_cases (Real.log n - Real.log d) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

end bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
