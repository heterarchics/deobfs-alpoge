module
public import Proofs.local_galois_implications
public import Mathlib.Data.Nat.ChineseRemainder

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc
open Polynomial Function bounded_height_framework.height_bound_implications.Core

theorem exists_nat_not_in_finset_local_embedding_approximation {K : Type} [Field K] [CharZero K] (s : Finset K) :
    ∃ t : ℕ, t ≤ s.card ∧ (t : K) ∉ s := by
  classical
  by_contra h
  push Not at h
  have hsub : (Finset.range (s.card + 1)).image (fun t : ℕ => (t : K)) ⊆ s := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    exact h t (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hc
  omega

section Padic
variable {q : ℕ} [hq : Fact q.Prime]

omit hq in
theorem prime_gt_one_local_embedding_approximation (hp : q.Prime) : (1 : ℚ) < q := by
  exact_mod_cast hp.one_lt

theorem padic_norm_le_implies_val_ge {x : ℚ} (hx : x ≠ 0) {e : ℤ}
    (h : padicNorm q x ≤ (q : ℚ) ^ (-e)) : e ≤ padicValRat q x := by
  rw [padicNorm.eq_zpow_of_nonzero hx] at h
  have := (zpow_le_zpow_iff_right₀ (prime_gt_one_local_embedding_approximation hq.out)).1 h
  omega

theorem padic_val_ge_implies_norm_le {x : ℚ} {e : ℤ} (h : x ≠ 0 → e ≤ padicValRat q x) :
    padicNorm q x ≤ (q : ℚ) ^ (-e) := by
  by_cases hx : x = 0
  · rw [hx, padicNorm.zero]
    exact zpow_nonneg (Nat.cast_nonneg q) _
  rw [padicNorm.eq_zpow_of_nonzero hx]
  exact zpow_le_zpow_right₀ (prime_gt_one_local_embedding_approximation hq.out).le (by linarith [h hx])

theorem int_pow_dvd_norm_bound {e : ℕ} {z : ℤ} (h : ((q ^ e : ℕ) : ℤ) ∣ z) :
    padicNorm q (z : ℚ) ≤ (q : ℚ) ^ (-(e : ℤ)) :=
  padicNorm.dvd_iff_norm_le.1 h

theorem approx_by_nat_padic {x : ℚ} (hx : padicNorm q x ≤ 1) (e : ℕ) :
    ∃ r : ℕ, padicNorm q (x - r) ≤ (q : ℚ) ^ (-(e : ℤ)) := by
  have integral_valued_implies_bounded_denominator := prime_gt_one_local_embedding_approximation hq.out
  have hden : ¬ q ∣ x.den := by
    intro hd
    have hnum : padicNorm q (x.num : ℚ) < 1 := by
      have hdn : padicNorm q ((x.den : ℤ) : ℚ) ≤ (q : ℚ) ^ (-((1 : ℕ) : ℤ)) :=
        int_pow_dvd_norm_bound (by simpa using Int.natCast_dvd_natCast.2 hd)
      have hxe : (x.num : ℚ) = x * ((x.den : ℤ) : ℚ) := by
        push_cast
        exact (Rat.mul_den_eq_num x).symm
      rw [hxe, padicNorm.mul]
      calc padicNorm q x * padicNorm q ((x.den : ℤ) : ℚ) ≤ 1 * (q : ℚ) ^ (-((1 : ℕ) : ℤ)) :=
            mul_le_mul hx hdn (padicNorm.nonneg _) zero_le_one
        _ < 1 := by
            rw [one_mul, Nat.cast_one, zpow_neg, zpow_one]
            exact inv_lt_one_of_one_lt₀ integral_valued_implies_bounded_denominator
    have ext_implies_cohomological_dimension_growth_bound : (q : ℤ) ∣ x.num := (padicNorm.int_lt_one_iff _).1 hnum
    have h1 : q ∣ Nat.gcd x.num.natAbs x.den :=
      Nat.dvd_gcd (Int.natCast_dvd.1 ext_implies_cohomological_dimension_growth_bound) hd
    rw [x.reduced] at h1
    exact hq.out.one_lt.ne' (Nat.dvd_one.1 h1)
  have hcop : Nat.Coprime x.den (q ^ e) :=
    (Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hq.out).2 hden)).symm
  have : NeZero (q ^ e) := ⟨pow_ne_zero e hq.out.ne_zero⟩
  refine ⟨((x.num : ZMod (q ^ e)) * (x.den : ZMod (q ^ e))⁻¹).val, ?_⟩
  set r : ℕ := ((x.num : ZMod (q ^ e)) * (x.den : ZMod (q ^ e))⁻¹).val with hr
  have hdvd : ((q ^ e : ℕ) : ℤ) ∣ x.num - x.den * r := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hr, ZMod.natCast_zmod_val, ← mul_assoc, mul_comm (x.den : ZMod (q ^ e)), mul_assoc,
      ZMod.coe_mul_inv_eq_one x.den hcop, mul_one, sub_self]
  have hxr : x - r = ((x.num - x.den * r : ℤ) : ℚ) / (x.den : ℚ) := by
    have moller_character_formula : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    push_cast
    rw [eq_div_iff moller_character_formula, sub_mul, Rat.mul_den_eq_num]
    ring
  have h_padic_norm_den : padicNorm q (x.den : ℚ) = 1 := (padicNorm.nat_eq_one_iff _).2 hden
  rw [hxr, padicNorm.div, h_padic_norm_den, div_one]
  exact int_pow_dvd_norm_bound hdvd

theorem congruent_mod_norm_bound {e z r : ℕ} (h : z ≡ r [MOD q ^ e]) :
    padicNorm q ((z : ℚ) - r) ≤ (q : ℚ) ^ (-(e : ℤ)) := by
  have h1 : ((q ^ e : ℕ) : ℤ) ∣ (z : ℤ) - r := by
    have := (Nat.modEq_iff_dvd.1 h.symm)
    simpa using this
  have := int_pow_dvd_norm_bound h1
  push_cast at this
  exact this

theorem padic_norm_of_prime_product {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (q_in_set : q ∈ S) (m : ℕ → ℕ) :
    padicNorm q ((∏ p ∈ S, p ^ m p : ℕ) : ℚ) = (q : ℚ) ^ (-(m q : ℤ)) := by
  rw [← Finset.mul_prod_erase S _ q_in_set]
  have h_prod_bound_2 : ¬ q ∣ ∏ p ∈ S.erase q, p ^ m p := by
    intro hd
    obtain ⟨p, hp, factorial_smul_divided_power⟩ := (Prime.dvd_finsetProd_iff hq.out.prime _).1 hd
    have hqp : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq.out (hS p (Finset.mem_of_mem_erase hp))).1
        (hq.out.dvd_of_dvd_pow factorial_smul_divided_power)
    exact (Finset.ne_of_mem_erase hp) hqp.symm
  rw [Nat.cast_mul, padicNorm.mul, (padicNorm.nat_eq_one_iff _).2 h_prod_bound_2, mul_one,
    padicNorm.eq_zpow_of_nonzero (by exact_mod_cast pow_ne_zero _ hq.out.ne_zero),
    padicValRat.of_nat, padicValNat.prime_pow]

end Padic

theorem local_coefficient_valuation_approximation : coefficient_valuation_implies_simultaneous_approximation := by
  classical
  intro hL hU L _ _ ι _ Φ S w B N a h
  set n := Fintype.card ι
  have hS : ∀ q ∈ S, q.Prime := fun q hq => (h q hq).1.1
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℕ, ∀ p, e p = N p + 3 * n * B p := ⟨_, fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ∏ p ∈ S, p ^ (2 * n * B p) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ∏ p ∈ S, p ^ e p := ⟨_, rfl⟩
  have hD0 : 0 < D := hD ▸ Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _
  have hP0 : 0 < P := hP ▸ Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _
  have h_eval_ne_zero_4 : (D : ℚ) ≠ 0 := by exact_mod_cast hD0.ne'
  have h_clearable_product : ∀ q ∈ S, padicNorm q (D : ℚ) = (q : ℚ) ^ (-((2 * n * B q : ℕ) : ℤ)) := by
    intro q q_in_set
    have : Fact q.Prime := ⟨hS q q_in_set⟩
    rw [hD]
    exact padic_norm_of_prime_product hS q_in_set _
  have hres : ∀ q k, ∃ r : ℕ, q ∈ S →
      padicNorm q ((D : ℚ) * (a q).coeff k - r) ≤ (q : ℚ) ^ (-(e q : ℤ)) := by
    intro q k
    by_cases q_in_set : q ∈ S
    · have : Fact q.Prime := ⟨hS q q_in_set⟩
      obtain ⟨hw, hB, total_coeff_degree, hint⟩ := h q q_in_set
      have hc : padicNorm q ((a q).coeff k) ≤ (q : ℚ) ^ (-(-(2 * n * B q : ℤ))) :=
        padic_val_ge_implies_norm_le fun hk => hL L ι Φ (w q) q (B q) (a q) hw hB total_coeff_degree hint k hk
      have h1 : padicNorm q ((D : ℚ) * (a q).coeff k) ≤ 1 := by
        rw [padicNorm.mul, h_clearable_product q q_in_set]
        calc (q : ℚ) ^ (-((2 * n * B q : ℕ) : ℤ)) * padicNorm q ((a q).coeff k)
            ≤ (q : ℚ) ^ (-((2 * n * B q : ℕ) : ℤ)) * (q : ℚ) ^ (-(-(2 * n * B q : ℤ))) :=
              mul_le_mul_of_nonneg_left hc (zpow_nonneg (Nat.cast_nonneg q) _)
          _ = 1 := by
              rw [← zpow_add₀ (Nat.cast_ne_zero.2 (hS q q_in_set).ne_zero)]
              push_cast
              simp
      obtain ⟨r, hr⟩ := approx_by_nat_padic h1 (e q)
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h' => absurd h' q_in_set⟩
  choose r hr using hres
  have hs0 : ∀ p ∈ S, p ^ e p ≠ 0 := fun p hp => pow_ne_zero _ (hS p hp).ne_zero
  have hcop : Set.Pairwise (S : Set ℕ) (Nat.Coprime on fun p => p ^ e p) := by
    intro p hp p' hp' kernel_nonzero
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hS p hp) (hS p' hp')).2 kernel_nonzero)
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℕ, ∀ k,
      z k = (Nat.chineseRemainderOfFinset (fun p => r p k) (fun p => p ^ e p) S hs0 hcop : ℕ) :=
    ⟨_, fun _ => rfl⟩
  have hzr : ∀ k, ∀ q ∈ S, z k ≡ r q k [MOD q ^ e q] := fun k q hq =>
    (hz k) ▸ (Nat.chineseRemainderOfFinset (fun p => r p k) (fun p => p ^ e p) S hs0 hcop).2 q hq
  have element_in_b : ∀ k, z k < P := fun k => by
    rw [hz k, hP]
    exact Nat.chineseRemainderOfFinset_lt_prod _ _ hs0 hcop
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℚ[X], b₀ = ∑ k ∈ Finset.range n, monomial k ((z k : ℚ) / D) := ⟨_, rfl⟩
  have c_zero_eq_b0 : ∀ k, b₀.coeff k = if k < n then (z k : ℚ) / D else 0 := by
    intro k
    simp [hb₀, coeff_monomial, Finset.mem_range]
  obtain ⟨c, hc⟩ : ∃ c : ℚ, c = (P : ℚ) / D := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hc ▸ div_ne_zero (by exact_mod_cast hP0.ne') h_eval_ne_zero_4
  obtain ⟨supported_by_K_only, supported_by_k⟩ : ∃ supported_by_K_only : L, supported_by_K_only = algebraMap ℚ L c := ⟨_, rfl⟩
  have spec_map_comp_eq : supported_by_K_only ≠ 0 := supported_by_k ▸ (map_ne_zero (algebraMap ℚ L)).2 hc0
  obtain ⟨t₁, ht₁, ht_not_in_finset⟩ := exists_nat_not_in_finset_local_embedding_approximation
    ((Finset.univ : Finset ι).offDiag.image fun nat_log_eval : ι × ι =>
      (aeval (Φ.ρ nat_log_eval.2) b₀ - aeval (Φ.ρ nat_log_eval.1) b₀) / (supported_by_K_only * (Φ.ρ nat_log_eval.1 - Φ.ρ nat_log_eval.2)))
  obtain ⟨t₀, ht₀, h_nat_not_in_finset⟩ := exists_nat_not_in_finset_local_embedding_approximation
    ((Finset.univ : Finset ι).image fun i : ι => -aeval (Φ.ρ i) b₀ / supported_by_K_only - (t₁ : L) * Φ.ρ i)
  have h_t1_le_nsq : t₁ ≤ n * n - n := by
    refine ht₁.trans (Finset.card_image_le.trans ?_)
    rw [Finset.offDiag_card, Finset.card_univ]
  have t0_le_n : t₀ ≤ n := by
    refine ht₀.trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_univ]
  obtain ⟨b, hb⟩ : ∃ b : ℚ[X], b = b₀ + C c * (C (t₀ : ℚ) + C (t₁ : ℚ) * X) := ⟨_, rfl⟩
  obtain ⟨Z, morphism_evaluation_at_points⟩ : ∃ Z : ℕ → ℕ, ∀ k, Z k =
      (if k < n then z k else 0) + ((if k = 0 then t₀ else 0) + (if k = 1 then t₁ else 0)) * P :=
    ⟨_, fun _ => rfl⟩
  have hbc : ∀ k, b.coeff k = (Z k : ℚ) / D := by
    intro k
    rw [hb, coeff_add, c_zero_eq_b0, coeff_C_mul, coeff_add, coeff_C, coeff_C_mul, coeff_X, morphism_evaluation_at_points, hc]
    split_ifs <;> first | omega | (push_cast; field_simp; done) | (push_cast; field_simp; ring)
  have w_closure_le : ∀ k, n ≤ k → Z k = 0 := by
    intro k hk
    rw [morphism_evaluation_at_points, ite_eq_right (by omega)]
    rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | transfer_prop_a
    · simp [show t₀ = 0 by omega]
    · have := Nat.mul_le_mul_right n (show n ≤ 1 by omega)
      simp [show t₁ = 0 by omega]
    · simp [show k ≠ 0 by omega, show k ≠ 1 by omega]
  have hb_mem : b.degree < n := by
    rw [degree_lt_iff_coeff_zero]
    intro k hk
    rw [hbc, w_closure_le k hk]
    simp
  have h_log_le_pj : ∀ p ∈ S, 0 ≤ Real.log p := fun p _ => Real.log_natCast_nonneg p
  have log_prod_eq_sum_log : ∀ m : ℕ → ℕ, Real.log ((∏ p ∈ S, p ^ m p : ℕ) : ℝ) = ∑ p ∈ S, (m p : ℝ) * Real.log p := by
    intro m
    push_cast
    rw [Real.log_prod fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.2 (hS p hp).ne_zero)]
    exact Finset.sum_congr rfl fun p _ => Real.log_pow _ _
  have h_log_nonneg_12 : Real.log D ≤ ∑ q ∈ S, ((N q : ℝ) + 4 * n * B q) * Real.log q + 2 * n + 2 := by
    rw [hD, log_prod_eq_sum_log]
    have : ∑ p ∈ S, ((2 * n * B p : ℕ) : ℝ) * Real.log p ≤ ∑ q ∈ S, ((N q : ℝ) + 4 * n * B q) * Real.log q :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (by
        push_cast
        nlinarith [(Nat.cast_nonneg (N p) : (0 : ℝ) ≤ N p),
          mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (Nat.cast_nonneg (B p) : (0 : ℝ) ≤ B p)]) (h_log_le_pj p hp)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h_le_to_nat : ∀ k, Z k ≤ (n * n + 1) * P := by
    intro k
    have hsum : (if k = 0 then t₀ else 0) + (if k = 1 then t₁ else 0) ≤ n * n := by
      have := Nat.le_mul_self n
      split_ifs <;> omega
    have hA : (if k < n then z k else 0) ≤ P := by
      split_ifs
      · exact (element_in_b k).le
      · exact Nat.zero_le _
    rw [morphism_evaluation_at_points]
    calc _ ≤ P + n * n * P := Nat.add_le_add hA (Nat.mul_le_mul_right P hsum)
      _ = (n * n + 1) * P := by ring
  have log_le_log_height : Real.log ((n : ℝ) * n + 1) ≤ 2 * n := by
    have h1 : (n : ℝ) * n + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 1 by positivity)
    push_cast at h2
    linarith
  have ring_equiv_mul_div_identity : ∀ k, bounded_height_framework.negation_vector (Z k : ℤ) ≤ ∑ q ∈ S, ((N q : ℝ) + 4 * n * B q) * Real.log q + 2 * n + 2 := by
    intro k
    unfold bounded_height_framework.negation_vector
    have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP0
    have hm : max 1 |((Z k : ℤ) : ℝ)| ≤ ((n : ℝ) * n + 1) * P := by
      rw [Int.cast_natCast, Nat.abs_cast]
      refine max_le ?_ (by exact_mod_cast h_le_to_nat k)
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    refine (Real.log_le_log (by positivity) hm).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), hP, log_prod_eq_sum_log]
    have : ∑ p ∈ S, (e p : ℝ) * Real.log p ≤ ∑ q ∈ S, ((N q : ℝ) + 4 * n * B q) * Real.log q :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (by
        rw [he]
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (Nat.cast_nonneg (B p) : (0 : ℝ) ≤ B p)])
        (h_log_le_pj p hp)
    linarith
  have h_poly_exists : ∀ q ∈ S, ∀ i, valuation_le_power_local_embedding_approximation (w q) q (N q) (aeval (Φ.ρ i) (b - a q)) := by
    intro q q_in_set i
    have : Fact q.Prime := ⟨hS q q_in_set⟩
    obtain ⟨hw, hB, total_coeff_degree, hint⟩ := h q q_in_set
    have h_deriv_degree_le : (b - a q).degree < n := lt_of_le_of_lt (degree_sub_le _ _) (max_lt hb_mem total_coeff_degree)
    refine hU L ι Φ (w q) q (B q) (N q) (b - a q) hw hB h_deriv_degree_le ?_ i
    intro k hk
    apply padic_norm_le_implies_val_ge hk
    by_cases main_result_q_submodule_and_formal_series : n ≤ k
    · exfalso
      apply hk
      rw [coeff_sub, hbc, w_closure_le k main_result_q_submodule_and_formal_series, (degree_lt_iff_coeff_zero _ _).1 total_coeff_degree k main_result_q_submodule_and_formal_series]
      simp
    push Not at main_result_q_submodule_and_formal_series
    have zero_character_bounded_denominator : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hS q q_in_set).ne_zero
    obtain ⟨s, hs⟩ : ∃ s : ℕ, Z k = z k + s * P := ⟨_, by rw [morphism_evaluation_at_points, ite_eq_left main_result_q_submodule_and_formal_series]⟩
    have hsplit : (b - a q).coeff k =
        (((z k : ℚ) - r q k) + (r q k - D * (a q).coeff k) + (s : ℚ) * P) / D := by
      rw [coeff_sub, hbc, hs]
      push_cast
      field_simp
      ring
    have h1 := congruent_mod_norm_bound (hzr k q q_in_set)
    have h2 : padicNorm q ((r q k : ℚ) - D * (a q).coeff k) ≤ (q : ℚ) ^ (-(e q : ℤ)) := by
      rw [← padicNorm.neg, neg_sub]
      exact hr q k q_in_set
    have h3 : padicNorm q ((s : ℚ) * P) ≤ (q : ℚ) ^ (-(e q : ℤ)) := by
      rw [padicNorm.mul]
      have h_divides_2 : ((q ^ e q : ℕ) : ℤ) ∣ (P : ℤ) :=
        Int.natCast_dvd_natCast.2 (hP ▸ Finset.dvd_prod_of_mem (fun p => p ^ e p) q_in_set)
      have h4 := int_pow_dvd_norm_bound h_divides_2
      push_cast at h4
      calc padicNorm q (s : ℚ) * padicNorm q (P : ℚ) ≤ 1 * (q : ℚ) ^ (-(e q : ℤ)) :=
            mul_le_mul (padicNorm.of_nat s) h4 (padicNorm.nonneg _) zero_le_one
        _ = _ := one_mul _
    have hnum : padicNorm q (((z k : ℚ) - r q k) + (r q k - D * (a q).coeff k) + (s : ℚ) * P)
        ≤ (q : ℚ) ^ (-(e q : ℤ)) :=
      padicNorm.nonarchimedean.trans (max_le (padicNorm.nonarchimedean.trans (max_le h1 h2)) h3)
    rw [hsplit, padicNorm.div, h_clearable_product q q_in_set, div_le_iff₀ (zpow_pos (by exact_mod_cast (hS q q_in_set).pos) _)]
    refine hnum.trans (le_of_eq ?_)
    rw [← zpow_add₀ zero_character_bounded_denominator, he]
    congr 1
    push_cast
    ring
  have heval : ∀ i, aeval (Φ.ρ i) b = aeval (Φ.ρ i) b₀ + supported_by_K_only * ((t₀ : L) + (t₁ : L) * Φ.ρ i) := by
    intro i
    rw [hb, supported_by_k]
    simp only [map_add, map_mul, aeval_C, aeval_X, map_natCast]
  have h_measure_bound : ∀ i, aeval (Φ.ρ i) b ≠ 0 := by
    intro i h0
    apply h_nat_not_in_finset
    refine Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩
    rw [heval] at h0
    rw [sub_eq_iff_eq_add, div_eq_iff spec_map_comp_eq]
    linear_combination -h0
  have hinj : Function.Injective fun i => aeval (Φ.ρ i) b := by
    intro i j hij
    by_contra kernel_nonzero
    apply ht_not_in_finset
    refine Finset.mem_image.2 ⟨(i, j), Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, kernel_nonzero⟩, ?_⟩
    have hij' : aeval (Φ.ρ i) b = aeval (Φ.ρ j) b := hij
    rw [heval, heval] at hij'
    have hd : Φ.ρ i - Φ.ρ j ≠ 0 := sub_ne_zero.2 fun h' => kernel_nonzero (Φ.inj h')
    rw [div_eq_iff (mul_ne_zero spec_map_comp_eq hd)]
    linear_combination -hij'
  refine ⟨b, hb_mem, ⟨D, hD0, h_log_nonneg_12, fun k => ⟨Z k, ?_, ring_equiv_mul_div_identity k⟩⟩, h_poly_exists, h_measure_bound, hinj⟩
  rw [hbc k]
  push_cast
  rfl

end bounded_height_framework.height_bound_implications.Loc
