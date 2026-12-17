module
public import Proofs.prime_height_bound
public import Proofs.hermite_effective_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma sum_union_le_sum_add_sum (A B : Finset ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ A ∪ B, f n ≤ ∑ n ∈ A, f n + ∑ n ∈ B, f n := by
  rw [← Finset.sum_union_inter]
  have := Finset.sum_nonneg (s := A ∩ B) (fun i _ => hf i)
  linarith

private lemma distinct_primes_not_in_proper_ideal {K : Type} [Field K] [NumberField K] {I : Ideal (𝓞 K)} (hI : I ≠ ⊤)
    {l l' : ℕ} (hl : l.Prime) (hl' : l'.Prime) (kernel_nonzero : l ≠ l') (h : (l : 𝓞 K) ∈ I)
    (h' : (l' : 𝓞 K) ∈ I) : False := by
  have hc : IsCoprime (l : ℤ) (l' : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hl hl').2 kernel_nonzero)
  obtain ⟨a, b, hab⟩ := hc.map (Int.castRingHom (𝓞 K))
  apply hI
  rw [Ideal.eq_top_iff_one, ← hab]
  simp only [eq_intCast, Int.cast_natCast]
  exact I.add_mem (I.mul_mem_left _ h) (I.mul_mem_left _ h')

private lemma log_bound_for_d_ge_one (d : ℝ) (hd : 1 ≤ d) :
    Real.log 2 + Real.log 3 + 8 * d * Real.log 3456 ≤ 72 * d := by
  have h2 := Real.log_two_lt_d9
  have linear_le_tower : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h12 : Real.log 4096 = 12 * Real.log 2 := by
    rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow]; norm_num
  have h3 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hb : Real.log 3456 ≤ Real.log 4096 := Real.log_le_log (by norm_num) (by norm_num)
  have hm : 8 * d * Real.log 3456 ≤ 8 * d * (12 * Real.log 2) :=
    mul_le_mul_of_nonneg_left (h12 ▸ hb) (by linarith)
  have exponential_inverse_for_level_two : 3 * Real.log 2 ≤ 3 * d * Real.log 2 := by nlinarith
  nlinarith

theorem height_one_spectrum_dichotomy (all_evals_vanish : prime_splitting_existence) {K : Type} [Field K] [NumberField K] (x : Fin 4 → K) (hx : ∀ k, x k ≠ 0)
    (h : ℝ) (hh : 0 ≤ h) (hsum : ∑ k, ht (x k) ≤ 4 * h + 4 * Real.log 3456) (p : ℕ) :
    (p : ℝ) ≤ non_cm_effective_bound (finrank ℚ K) |(discr K : ℝ)| h ∨
    ∃ (l : ℕ) (q : HeightOneSpectrum (𝓞 K)), l.Prime ∧ 5 ≤ l ∧ l ≠ p ∧
      (l : ℝ) ≤ non_cm_effective_bound (finrank ℚ K) |(discr K : ℝ)| h ∧ Ideal.absNorm q.asIdeal = l ∧
      ∀ k, valuation_log_at q (x k) = 0 := by
  classical
  choose S hSp h_span_eq_germ_submodule h_s_exists using fun k => finite_prime_set_height_bound (x k) (hx k)
  set T : Finset ℕ := {2, 3} ∪ (S 0 ∪ S 1 ∪ S 2 ∪ S 3) with hT
  have hsub : ∀ k, S k ⊆ T := by
    intro k a ha
    fin_cases k <;> simp_all
  have h_cd_positive : ∀ l ∈ T, l.Prime := by
    intro l hl
    rw [hT, Finset.mem_union] at hl
    rcases hl with hl | hl
    · rcases Finset.mem_insert.1 hl with rfl | hl
      · exact Nat.prime_two
      · rw [Finset.mem_singleton.1 hl]; exact Nat.prime_three
    · simp only [Finset.mem_union] at hl
      rcases hl with ((hl | hl) | hl) | hl
      · exact hSp 0 l hl
      · exact hSp 1 l hl
      · exact hSp 2 l hl
      · exact hSp 3 l hl
  have moller_column_decomposition : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have nonvanishing_log_representation : ∀ n : ℕ, 0 ≤ Real.log n := fun n => Real.log_natCast_nonneg n
  have log_norm_bound_2 : ∑ l ∈ T, Real.log l ≤ 8 * finrank ℚ K * (h + 9) := by
    have h_log_sum_two_three : ∑ l ∈ ({2, 3} : Finset ℕ), Real.log l = Real.log 2 + Real.log 3 := by
      rw [Finset.sum_pair (by norm_num)]; norm_num
    have hu := sum_union_le_sum_add_sum {2, 3} (S 0 ∪ S 1 ∪ S 2 ∪ S 3) nonvanishing_log_representation
    have hu1 := sum_union_le_sum_add_sum (S 0 ∪ S 1 ∪ S 2) (S 3) nonvanishing_log_representation
    have hu2 := sum_union_le_sum_add_sum (S 0 ∪ S 1) (S 2) nonvanishing_log_representation
    have hu3 := sum_union_le_sum_add_sum (S 0) (S 1) nonvanishing_log_representation
    have hs := hsum
    rw [Fin.sum_univ_four] at hs
    have hm := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ K)
    have hk := log_bound_for_d_ge_one (finrank ℚ K) moller_column_decomposition
    have h0 := h_s_exists 0
    have h1 := h_s_exists 1
    have h2 := h_s_exists 2
    have h3 := h_s_exists 3
    rw [hT]
    linarith
  have hS0 : (1 : ℝ) ≤ 8 * finrank ℚ K * (h + 9) := by nlinarith
  obtain ⟨l, hl, h_u_exists, hlb, q, hq_max, hlq, ext_implies_cohomological_dimension_growth_bound⟩ :=
    all_evals_vanish K T (8 * finrank ℚ K * (h + 9)) h_cd_positive hS0 log_norm_bound_2
  have hD : 1 ≤ (discr K).natAbs := Int.natAbs_pos.2 (discr_ne_zero K)
  have hB := non_cm_effective_bound_upper_inequality (finrank ℚ K) (discr K).natAbs h Module.finrank_pos hD hh
  have hcast : (((discr K).natAbs : ℕ) : ℝ) = |(discr K : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hcast] at hB
  have valuation_bound_11 : (l : ℝ) ≤ non_cm_effective_bound (finrank ℚ K) |(discr K : ℝ)| h :=
    (Nat.cast_le.2 hlb).trans hB
  have linear_le_tower : l ≠ 2 := fun e => h_u_exists (by rw [hT, e]; simp)
  have h_witness_48 : l ≠ 3 := fun e => h_u_exists (by rw [hT, e]; simp)
  have h_norm_bound_12 : 5 ≤ l := by
    by_contra hlt
    have h_pow_ne_zero := hl.two_le
    interval_cases l
    · exact linear_le_tower rfl
    · exact h_witness_48 rfl
    · exact absurd hl (by norm_num)
  by_cases ring_equiv_mul_div_identity : l = p
  · left
    rw [← ring_equiv_mul_div_identity]
    exact valuation_bound_11
  · right
    have q_ne_bot : q ≠ ⊥ := by
      intro e
      rw [e, Ideal.absNorm_bot] at ext_implies_cohomological_dimension_growth_bound
      exact hl.ne_zero ext_implies_cohomological_dimension_growth_bound.symm
    refine ⟨l, ⟨q, hq_max.isPrime, q_ne_bot⟩, hl, h_norm_bound_12, ring_equiv_mul_div_identity, valuation_bound_11, ext_implies_cohomological_dimension_growth_bound, fun k => ?_⟩
    by_contra hk
    obtain ⟨l', h_exists_l, l'_property⟩ := h_span_eq_germ_submodule k ⟨q, hq_max.isPrime, q_ne_bot⟩ hk
    have h_l_in_t := hsub k h_exists_l
    exact distinct_primes_not_in_proper_ideal hq_max.ne_top hl (h_cd_positive l' h_l_in_t) (fun e => h_u_exists (e ▸ h_l_in_t)) hlq l'_property

end valuation_height_bounds_4
