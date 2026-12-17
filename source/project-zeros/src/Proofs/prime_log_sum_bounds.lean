module
public import Proofs.weighted_prime_exception_bound

@[expose] public section

open scoped BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.prime_log_sum_avoidance

open additive_combinatorics_sieve

theorem sum_log_primes_dividing_d_bound (A : Finset Nat.Primes) {d : ℤ} (hd : d ≠ 0) :
    ∑ P ∈ A.filter (fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ d), Real.log (P : ℕ) ≤ Real.log |(d : ℝ)| := by
  classical
  set B := A.filter (fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ d)
  have hn : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd
  have hsub : B.map ⟨fun P : Nat.Primes => (P : ℕ), Nat.Primes.coe_nat_injective⟩ ⊆ d.natAbs.primeFactors := by
    intro p hp
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp
    obtain ⟨P, hP, rfl⟩ := hp
    have h_divides_2 : ((P : ℕ) : ℤ) ∣ d := (Finset.mem_filter.mp hP).2
    exact Nat.mem_primeFactors.mpr ⟨P.2, Int.natCast_dvd.mp h_divides_2, hn⟩
  have h1 : ∑ P ∈ B, Real.log (P : ℕ) ≤ ∑ p ∈ d.natAbs.primeFactors, Real.log p := by
    have e : ∑ p ∈ B.map ⟨fun P : Nat.Primes => (P : ℕ), Nat.Primes.coe_nat_injective⟩, Real.log (p : ℝ)
        = ∑ P ∈ B, Real.log ((P : ℕ) : ℝ) := Finset.sum_map _ _ _
    rw [← e]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => Real.log_natCast_nonneg p
  have h2 : ∑ p ∈ d.natAbs.primeFactors, Real.log p = Real.log ((∏ p ∈ d.natAbs.primeFactors, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have h3 : ((∏ p ∈ d.natAbs.primeFactors, p : ℕ) : ℝ) ≤ |(d : ℝ)| := by
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd d.natAbs)
    have habs : ((d.natAbs : ℕ) : ℝ) = |(d : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [← habs]; exact_mod_cast hle
  have hpos : (0 : ℝ) < ((∏ p ∈ d.natAbs.primeFactors, p : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
  calc ∑ P ∈ B, Real.log (P : ℕ) ≤ _ := h1
    _ = _ := h2
    _ ≤ Real.log |(d : ℝ)| := Real.log_le_log hpos h3

theorem injective_mod_p_avoidance_prime_log_sum_avoidance (ω : prime_weight_structure) (c₁ : ℕ) {T H : ℝ} {k : ℕ} (ν : Fin k → ℤ) (hinj : Function.Injective ν)
    (s : ℤ) (hs : ∀ u, s ≠ ν u) (hT : 100 ≤ T) (hk : (k : ℝ) ≤ T ^ ((1 : ℝ) / 100)) (hH : 1 ≤ H)
    (log_bound_30 : Real.log H ≤ T ^ ((1 : ℝ) / 100)) (hν : ∀ u, (|ν u| : ℝ) ≤ H) (h_exp_bound_35 : (|s| : ℝ) ≤ H)
    (hΛ : T ^ (c₁ + 2) ≤ ω.Λ) :
    ω.weight_exception_sum_bound (T ^ c₁)⁻¹ fun P => Function.Injective (fun v => (ν v : ZMod P)) ∧
      ∀ v, (ν v : ZMod P) ≠ (s : ZMod P) := by
  classical
  set pair_equality_indicator : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => p.1 ≠ p.2) with h_complex_sign
  set f : Nat.Primes → ℝ := fun P =>
    (∑ p ∈ pair_equality_indicator, if ((P : ℕ) : ℤ) ∣ ν p.1 - ν p.2 then (1 : ℝ) else 0) +
      ∑ u : Fin k, if ((P : ℕ) : ℤ) ∣ s - ν u then (1 : ℝ) else 0 with hf
  have rational_in_zmultiples_implies_zero : ∀ P, 0 ≤ f P := fun P => by
    simp only [hf]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  have log_product_eq : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hdiff : ∀ d : ℤ, d ≠ 0 → |(d : ℝ)| ≤ 2 * H →
      ∑ P ∈ ω.S, (if ((P : ℕ) : ℤ) ∣ d then (1 : ℝ) else 0) * Real.log (P : ℕ) ≤ Real.log (2 * H) := by
    intro d hd d_le_h
    have hd' : (0 : ℝ) < |(d : ℝ)| := abs_pos.mpr (by exact_mod_cast hd)
    calc ∑ P ∈ ω.S, (if ((P : ℕ) : ℤ) ∣ d then (1 : ℝ) else 0) * Real.log (P : ℕ)
        = ∑ P ∈ ω.S.filter (fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ d), Real.log (P : ℕ) := by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun P _ => by split_ifs <;> simp
      _ ≤ Real.log |(d : ℝ)| := sum_log_primes_dividing_d_bound ω.S hd
      _ ≤ Real.log (2 * H) := Real.log_le_log hd' d_le_h
  have hνs : ∀ u v, |((ν u - ν v : ℤ) : ℝ)| ≤ 2 * H := fun u v => by
    push_cast
    have := abs_sub (ν u : ℝ) (ν v); have := hν u; have := hν v; linarith
  have h_sum_bound_5 : ∀ u, |((s - ν u : ℤ) : ℝ)| ≤ 2 * H := fun u => by
    push_cast
    have := abs_sub (s : ℝ) (ν u); have := hν u; linarith
  have hB : ∑ P ∈ ω.S, f P * Real.log (P : ℕ) ≤ ((k : ℝ) ^ 2 + k) * Real.log (2 * H) := by
    simp only [hf, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (s := ω.S) (t := pair_equality_indicator), Finset.sum_comm (s := ω.S) (t := Finset.univ)]
    have hpc : (pair_equality_indicator.card : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : pair_equality_indicator.card ≤ k * k := by
        calc pair_equality_indicator.card ≤ (Finset.univ : Finset (Fin k × Fin k)).card := Finset.card_filter_le _ _
          _ = k * k := by simp
      rw [sq]; exact_mod_cast this
    have e1 : ∑ p ∈ pair_equality_indicator, ∑ P ∈ ω.S, (if ((P : ℕ) : ℤ) ∣ ν p.1 - ν p.2 then (1 : ℝ) else 0) * Real.log (P : ℕ)
        ≤ (k : ℝ) ^ 2 * Real.log (2 * H) := by
      calc _ ≤ ∑ _p ∈ pair_equality_indicator, Real.log (2 * H) := Finset.sum_le_sum fun p hp => by
            refine hdiff _ ?_ (hνs _ _)
            have kernel_nonzero_2 : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
            exact sub_ne_zero.mpr (hinj.ne kernel_nonzero_2)
        _ = pair_equality_indicator.card * Real.log (2 * H) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hpc log_product_eq
    have e2 : ∑ u : Fin k, ∑ P ∈ ω.S, (if ((P : ℕ) : ℤ) ∣ s - ν u then (1 : ℝ) else 0) * Real.log (P : ℕ)
        ≤ (k : ℝ) * Real.log (2 * H) := by
      calc _ ≤ ∑ _u : Fin k, Real.log (2 * H) :=
            Finset.sum_le_sum fun u _ => hdiff _ (sub_ne_zero.mpr (hs u)) (h_sum_bound_5 u)
        _ = _ := by simp
    linarith
  have hM := ω.from_weighted_log_bound f rational_in_zmultiples_implies_zero one_pos hB
  refine prime_weight_structure.weight_exception_sum_bound.mono ω hM ?_ ?_
  ·
    set t : ℝ := T ^ ((1 : ℝ) / 100) with ht
    have valuation_subring_integral : (0 : ℝ) < T := by linarith
    have height_eq_one_when_in_ring : 1 ≤ t := Real.one_le_rpow (by linarith) (by norm_num)
    have t_ge_hundred : t ^ (100 : ℕ) = T := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
    have max_coefficient_norm : t ^ (3 : ℕ) ≤ T := by
      rw [← t_ge_hundred]; exact pow_le_pow_right₀ height_eq_one_when_in_ring (by norm_num)
    have h_log_two_nonneg : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hlH : Real.log (2 * H) ≤ 2 * t := by
      rw [Real.log_mul (by norm_num) (by linarith)]; linarith
    have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have degree_le_x : (k : ℝ) ^ 2 + k ≤ 2 * t ^ 2 := by nlinarith
    have b_le_g_sub_u : ((k : ℝ) ^ 2 + k) * Real.log (2 * H) ≤ T ^ 2 := by
      calc ((k : ℝ) ^ 2 + k) * Real.log (2 * H) ≤ (2 * t ^ 2) * (2 * t) :=
            mul_le_mul degree_le_x hlH log_product_eq (by positivity)
        _ = 4 * t ^ (3 : ℕ) := by ring
        _ ≤ 4 * T := by linarith
        _ ≤ T ^ 2 := by nlinarith
    have h_continuous_3 : (0 : ℝ) < T ^ c₁ := pow_pos valuation_subring_integral _
    rw [one_mul, div_le_iff₀ ω.h_lambda_positive]
    calc ((k : ℝ) ^ 2 + k) * Real.log (2 * H) ≤ T ^ 2 := b_le_g_sub_u
      _ = (T ^ c₁)⁻¹ * T ^ (c₁ + 2) := by rw [pow_add]; field_simp
      _ ≤ (T ^ c₁)⁻¹ * ω.Λ := mul_le_mul_of_nonneg_left hΛ (inv_nonneg.mpr h_continuous_3.le)
  ·
    intro P _ hP
    have h_sum_bound_23 : ∀ p ∈ pair_equality_indicator, ¬ ((P : ℕ) : ℤ) ∣ ν p.1 - ν p.2 := by
      intro p hp h_forall_k_j
      have h1 : (1 : ℝ) ≤ ∑ p ∈ pair_equality_indicator, if ((P : ℕ) : ℤ) ∣ ν p.1 - ν p.2 then (1 : ℝ) else 0 := by
        have := Finset.single_le_sum (f := fun p : Fin k × Fin k => if ((P : ℕ) : ℤ) ∣ ν p.1 - ν p.2 then (1 : ℝ) else 0)
          (fun q _ => ite_nonneg zero_le_one le_rfl) hp
        simpa [h_forall_k_j] using this
      have h2 : (0 : ℝ) ≤ ∑ u : Fin k, if ((P : ℕ) : ℤ) ∣ s - ν u then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have : f P < 1 := hP
      simp only [hf] at this
      linarith
    have h_sum_eq_3 : ∀ u, ¬ ((P : ℕ) : ℤ) ∣ s - ν u := by
      intro u h_forall_k_j
      have h1 : (1 : ℝ) ≤ ∑ u : Fin k, if ((P : ℕ) : ℤ) ∣ s - ν u then (1 : ℝ) else 0 := by
        have := Finset.single_le_sum (f := fun u : Fin k => if ((P : ℕ) : ℤ) ∣ s - ν u then (1 : ℝ) else 0)
          (fun q _ => ite_nonneg zero_le_one le_rfl) (Finset.mem_univ u)
        simpa [h_forall_k_j] using this
      have h2 : (0 : ℝ) ≤ ∑ p ∈ pair_equality_indicator, if ((P : ℕ) : ℤ) ∣ ν p.1 - ν p.2 then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have : f P < 1 := hP
      simp only [hf] at this
      linarith
    refine ⟨fun u v huv => ?_, fun v boolean_component_weight => ?_⟩
    · by_contra kernel_nonzero_2
      have h_forall_k_j : ((P : ℕ) : ℤ) ∣ ν v - ν u := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp huv
      exact h_sum_bound_23 (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, kernel_nonzero_2⟩) (by
        have := dvd_neg.mpr h_forall_k_j; simpa using this)
    · exact h_sum_eq_3 v ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp boolean_component_weight)

end spectral_character_approximation.global_zeta_properties.prime_log_sum_avoidance
