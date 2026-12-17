module
public import Proofs.gaussian_theta_degree_bound
public import Mathlib.Computability.Primrec.Basic

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open NumberField Height Module IsDedekindDomain

section measure_minkowski_constructions

variable {K : Type} [Field K] [NumberField K]

private lemma logHeight_natural_bound (n : ℕ) :
    logHeight₁ (n : K) ≤ finrank ℚ K * Real.log n := by
  have hn : ((n : ℕ) : K) = ∑ _i ∈ Finset.range n, (1 : K) := by simp
  rw [hn]
  refine (logHeight₁_sum_le _ _).trans ?_
  simp [logHeight₁_one, totalWeight_eq_finrank]

private lemma logHeight_integer_bound_gaussian_theta_transformations (c : ℤ) :
    logHeight₁ (c : K) ≤ finrank ℚ K * Real.log c.natAbs := by
  rcases Int.natAbs_eq c with h | h <;> rw [h] <;>
    simpa using logHeight_natural_bound (K := K) c.natAbs

private lemma log_monotone_nat_gaussian_theta_transformations {a b : ℕ} (h : a ≤ b) : Real.log a ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

private lemma log_height_rational_embedding_bound (c : ℚ) :
    logHeight₁ (c : K) ≤ 2 * finrank ℚ K * logHeight₁ c := by
  have hc : (c : K) = (c.num : K) * ((c.den : ℤ) : K)⁻¹ := by
    rw [Rat.cast_def]; push_cast; ring
  rw [hc]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv]
  have h1 := logHeight_integer_bound_gaussian_theta_transformations (K := K) c.num
  have h2 := logHeight_integer_bound_gaussian_theta_transformations (K := K) (c.den : ℤ)
  have hm := Rat.logHeight₁_eq_log_max c
  have hnum : Real.log (c.num.natAbs : ℝ) ≤ logHeight₁ c := by
    rw [hm]; exact log_monotone_nat_gaussian_theta_transformations (le_max_left _ _)
  have hden : Real.log ((c.den : ℤ).natAbs : ℝ) ≤ logHeight₁ c := by
    rw [hm, Int.natAbs_natCast]; exact log_monotone_nat_gaussian_theta_transformations (le_max_right _ _)
  have hw : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hnum hw, mul_le_mul_of_nonneg_left hden hw]

private lemma logHeight_aeval_univariate_bound (p : Polynomial ℚ) (θ : K) :
    logHeight₁ (Polynomial.aeval θ p) ≤ finrank ℚ K * Real.log (p.natDegree + 1) +
      ∑ i ∈ Finset.range (p.natDegree + 1),
        (2 * finrank ℚ K * logHeight₁ (p.coeff i) + i * logHeight₁ θ) := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [totalWeight_eq_finrank, Finset.card_range]
  push_cast
  gcongr with i hi
  rw [Algebra.smul_def, eq_ratCast]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_pow]
  gcongr
  exact log_height_rational_embedding_bound _

private lemma logHeight_aeval_multivariate_bound {ι : Type} [Fintype ι] (P : MvPolynomial ι ℤ) (x : ι → K)
    (B : ℝ) (hx : ∀ i, logHeight₁ (x i) ≤ B) :
    logHeight₁ (MvPolynomial.aeval x P) ≤ finrank ℚ K * (Real.log P.support.card +
      ∑ m ∈ P.support, Real.log (P.coeff m).natAbs) +
      (∑ m ∈ P.support, ∑ i, (m i : ℝ)) * B := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  have key : ∀ m ∈ P.support, logHeight₁ (algebraMap ℤ K (P.coeff m) * ∏ i, x i ^ m i) ≤
      finrank ℚ K * Real.log (P.coeff m).natAbs + (∑ i, (m i : ℝ)) * B := by
    intro m _
    refine (logHeight₁_mul_le _ _).trans (add_le_add ?_ ?_)
    · rw [eq_intCast]; exact logHeight_integer_bound_gaussian_theta_transformations _
    · refine (logHeight₁_prod_le _ _).trans ?_
      rw [Finset.sum_mul]
      gcongr with i
      rw [logHeight₁_pow]
      exact mul_le_mul_of_nonneg_left (hx i) (Nat.cast_nonneg _)
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  have := logHeight₁_sum_le (K := K) P.support
    (fun m => algebraMap ℤ K (P.coeff m) * ∏ i, x i ^ m i)
  rw [totalWeight_eq_finrank] at this
  linarith

private lemma logHeight_pair_bound {β : K} {B : ℝ}
    (h : logHeight ![(1 : K), β] / finrank ℚ K ≤ B) : logHeight₁ β ≤ finrank ℚ K * B := by
  rw [logHeight₁_eq_logHeight, logHeight_swap]
  have hpos : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rwa [div_le_iff₀ hpos, mul_comm] at h

end measure_minkowski_constructions

section Primes

private lemma sum_prime_factors_log_bound {N : ℕ} (hN : N ≠ 0) :
    ∑ q ∈ N.primeFactors, Real.log q ≤ Real.log N := by
  calc ∑ q ∈ N.primeFactors, Real.log q = Real.log ((∏ q ∈ N.primeFactors, q : ℕ) : ℝ) := by
        push_cast
        rw [Real.log_prod]
        intro q hq
        exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero
    _ ≤ Real.log N :=
        log_monotone_nat_gaussian_theta_transformations (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd _))

private lemma finset_union_sum_subadditive {s t : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q) :
    ∑ q ∈ s ∪ t, f q ≤ ∑ q ∈ s, f q + ∑ q ∈ t, f q := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun q _ => hf q)

private lemma finset_biUnion_sum_subadditive {α : Type} (s : Finset α)
    (F : α → Finset ℕ) {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q) :
    ∑ q ∈ s.biUnion F, f q ≤ ∑ a ∈ s, ∑ q ∈ F a, f q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    linarith [finset_union_sum_subadditive (s := F a) (t := s.biUnion F) hf]

variable {K : Type} [Field K] [NumberField K]

private def denominator_prime_factors (β : K) : Finset ℕ := (Algebra.natDenominator β).primeFactors

private lemma nat_denominator_ne_zero_gaussian_theta_transformations (β : K) : Algebra.natDenominator β ≠ 0 := by
  obtain ⟨n, hn, -, hint⟩ := NumberField.exists_nat_le_mulHeight₁ β
  rw [← nsmul_eq_mul, ← Algebra.natDenominator_dvd_iff] at hint
  intro h
  rw [h] at hint
  exact hn (Nat.eq_zero_of_zero_dvd hint)

private lemma log_prime_factors_le_log_height (β : K) :
    ∑ q ∈ denominator_prime_factors β, Real.log q ≤ logHeight₁ β := by
  have h0 := nat_denominator_ne_zero_gaussian_theta_transformations β
  refine (sum_prime_factors_log_bound h0).trans ?_
  rw [logHeight₁_eq_log_mulHeight₁]
  exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0)
    (natDenominator_le_mulHeight₁ β)

omit [NumberField K] in
private lemma prime_in_ideal_not_divides_implies_not_in_ideal (w : HeightOneSpectrum (𝓞 K)) {q m : ℕ} (hq : q.Prime)
    (hqm : ¬ q ∣ m) (hw : (q : 𝓞 K) ∈ w.asIdeal) : (m : 𝓞 K) ∉ w.asIdeal := by
  intro hm
  have hcop : IsCoprime (q : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq).2 hqm)
  obtain ⟨a, b, hab⟩ := hcop
  have h1 : (a : 𝓞 K) * q + b * m = 1 := by
    have := congrArg (Int.cast : ℤ → 𝓞 K) hab
    push_cast at this
    exact this
  have : (1 : 𝓞 K) ∈ w.asIdeal := h1 ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hw)
    (w.asIdeal.mul_mem_left _ hm)
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)

private lemma valuation_bound_via_coprime_integral (w : HeightOneSpectrum (𝓞 K)) {q m : ℕ}
    {β : K} (hq : q.Prime) (hqm : ¬ q ∣ m) (hw : (q : 𝓞 K) ∈ w.asIdeal)
    (hint : IsIntegral ℤ ((m : K) * β)) : w.valuation K β ≤ 1 := by
  have h1 : w.valuation K ((m : K) * β) ≤ 1 := by
    have : (m : K) * β = algebraMap (𝓞 K) K (⟨(m : K) * β, hint⟩ : 𝓞 K) := rfl
    rw [this]
    exact w.valuation_le_one _
  have h2 : w.valuation K (m : K) = 1 := by
    have : (m : K) = algebraMap (𝓞 K) K (m : 𝓞 K) := by simp
    rw [this]
    exact w.valuation_eq_one_iff_notMem.2 (prime_in_ideal_not_divides_implies_not_in_ideal w hq hqm hw)
  rwa [map_mul, h2, one_mul] at h1

private lemma valuation_bound_outside_denominator_primes (w : HeightOneSpectrum (𝓞 K)) {q : ℕ} {β : K}
    (hq : q.Prime) (hw : (q : 𝓞 K) ∈ w.asIdeal) (q_in_set : q ∉ denominator_prime_factors β) :
    w.valuation K β ≤ 1 := by
  refine valuation_bound_via_coprime_integral w hq (m := Algebra.natDenominator β) ?_ hw ?_
  · exact fun h => q_in_set (Nat.mem_primeFactors.2 ⟨hq, h, nat_denominator_ne_zero_gaussian_theta_transformations β⟩)
  · rw [← nsmul_eq_mul]; exact Algebra.isIntegral_natDenominator_smul β

private lemma valuation_bound_extension_gaussian_theta_transformations {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (w : HeightOneSpectrum (𝓞 L')) {q : ℕ} {β : L}
    (hq : q.Prime) (hw : (q : 𝓞 L') ∈ w.asIdeal) (q_in_set : q ∉ denominator_prime_factors β) :
    w.valuation L' (algebraMap L L' β) ≤ 1 := by
  refine valuation_bound_via_coprime_integral w hq (m := Algebra.natDenominator β) ?_ hw ?_
  · exact fun h => q_in_set (Nat.mem_primeFactors.2 ⟨hq, h, nat_denominator_ne_zero_gaussian_theta_transformations β⟩)
  · have hint := Algebra.isIntegral_natDenominator_smul β
    rw [nsmul_eq_mul] at hint
    have := hint.map (algebraMap L L').toIntAlgHom
    simpa using this

private lemma valuation_eq_one_if_inverse_bounded (w : HeightOneSpectrum (𝓞 K)) {β : K} (hβ : β ≠ 0)
    (h1 : w.valuation K β ≤ 1) (h2 : w.valuation K β⁻¹ ≤ 1) : w.valuation K β = 1 := by
  rw [map_inv₀] at h2
  have hpos : 0 < w.valuation K β := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hβ
  exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

end Primes

section Bounds

private lemma log_height_derivative_minpoly_bound {L : Type} [Field L] [NumberField L] {θ : L} {d : ℕ}
    {B centralizer_extension : ℝ} (hd : finrank ℚ L ≤ d) (hθ : logHeight₁ θ ≤ B)
    (hc : ∀ k, logHeight₁ ((minpoly ℚ θ).coeff k) ≤ centralizer_extension) (hB : 0 ≤ B) (hBc : 0 ≤ centralizer_extension) :
    logHeight₁ (Polynomial.aeval θ (Polynomial.derivative (minpoly ℚ θ))) ≤
      finrank ℚ L * Real.log (d + 1) +
        (d + 1) * (2 * finrank ℚ L * (centralizer_extension + Real.log (d + 1)) + d * B) := by
  set p := Polynomial.derivative (minpoly ℚ θ) with hp
  have hN : p.natDegree ≤ d :=
    (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans
      ((minpoly.natDegree_le θ).trans hd))
  have hw : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have nonvanishing_log_representation : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
  refine (logHeight_aeval_univariate_bound p θ).trans ?_
  have hN' : (p.natDegree : ℝ) ≤ d := by exact_mod_cast hN
  have log_height_bound_2 : ∀ i ∈ Finset.range (p.natDegree + 1),
      2 * (finrank ℚ L : ℝ) * logHeight₁ (p.coeff i) + i * logHeight₁ θ ≤
        2 * finrank ℚ L * (centralizer_extension + Real.log (d + 1)) + d * B := by
    intro i hi
    have hi' : (i : ℝ) ≤ d := by
      have := Finset.mem_range.1 hi
      exact_mod_cast (Nat.lt_succ_iff.1 this).trans hN
    have hcoeff : logHeight₁ (p.coeff i) ≤ centralizer_extension + Real.log (d + 1) := by
      rw [hp, Polynomial.coeff_derivative]
      refine (logHeight₁_mul_le _ _).trans (add_le_add (hc _) ?_)
      have h1 := logHeight_natural_bound (K := ℚ) (i + 1)
      rw [Module.finrank_self, Nat.cast_one, one_mul] at h1
      push_cast at h1
      exact h1.trans (Real.log_le_log (by positivity) (by linarith))
    have h_theta_4 : (i : ℝ) * logHeight₁ θ ≤ d * B :=
      mul_le_mul hi' hθ (zero_le_logHeight₁ θ) moller_character_formula
    nlinarith [mul_le_mul_of_nonneg_left hcoeff (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ L)]
  have hsum := Finset.sum_le_sum log_height_bound_2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hτ : 0 ≤ 2 * (finrank ℚ L : ℝ) * (centralizer_extension + Real.log (d + 1)) + d * B := by positivity
  have h1 : (finrank ℚ L : ℝ) * Real.log (p.natDegree + 1) ≤ finrank ℚ L * Real.log (d + 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hw
  have h2 : ((p.natDegree + 1 : ℕ) : ℝ) * (2 * (finrank ℚ L : ℝ) * (centralizer_extension + Real.log (d + 1)) + d * B)
      ≤ (d + 1) * (2 * finrank ℚ L * (centralizer_extension + Real.log (d + 1)) + d * B) :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith) hτ
  linarith

private lemma algebraic_inequality_main_gaussian_theta_transformations {w d T P C' log_cubed_bound : ℝ} (hw : 0 ≤ w) (h_wd_eq : w ≤ d) (hT : 1 ≤ T)
    (hP : 0 ≤ P) (hC' : 0 ≤ C') (hlg : 0 ≤ log_cubed_bound) :
    w * log_cubed_bound + (d + 1) * (2 * w * (C' * (w * (P * T) + 1) + log_cubed_bound) + d * (w * (P * T))) ≤
      w * ((log_cubed_bound + (d + 1) * (2 * (C' * (d * P + 1) + log_cubed_bound) + d * P)) * T) := by
  have hd : 0 ≤ d := hw.trans h_wd_eq
  have wronskian_vanishing_membership : 0 ≤ P * T := mul_nonneg hP (by linarith)
  have e1 : w * log_cubed_bound ≤ w * (log_cubed_bound * T) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hlg hT) hw
  have e2 : C' * (w * (P * T) + 1) ≤ C' * ((d * P + 1) * T) := by
    refine mul_le_mul_of_nonneg_left ?_ hC'
    have := mul_le_mul_of_nonneg_right h_wd_eq wronskian_vanishing_membership
    linarith
  have eval_rename_sum_inr_eq_aeval_map : 2 * w * (C' * (w * (P * T) + 1) + log_cubed_bound) ≤ 2 * w * (C' * ((d * P + 1) * T) + log_cubed_bound * T) :=
    mul_le_mul_of_nonneg_left (add_le_add e2 (le_mul_of_one_le_right hlg hT)) (by linarith)
  have bounded_rational_projection_from_linear_map := mul_le_mul_of_nonneg_left (add_le_add_left eval_rename_sum_inr_eq_aeval_map (d * (w * (P * T))))
    (by linarith : (0 : ℝ) ≤ d + 1)
  have bounded_height_and_index_main_implication : w * (log_cubed_bound * T) + (d + 1) * (d * (w * (P * T)) + 2 * w * (C' * ((d * P + 1) * T) +
      log_cubed_bound * T)) = w * ((log_cubed_bound + (d + 1) * (2 * (C' * (d * P + 1) + log_cubed_bound) + d * P)) * T) := by ring
  have nonzero_weight_existence_main_implication_chains_2 : (d + 1) * (2 * w * (C' * (w * (P * T) + 1) + log_cubed_bound) + d * (w * (P * T))) =
      (d + 1) * (d * (w * (P * T)) + 2 * w * (C' * (w * (P * T) + 1) + log_cubed_bound)) := by ring
  linarith

private lemma linear_inequality_bound_gaussian_theta_transformations {w K1 K2 P T B : ℝ} (hw : 0 ≤ w) (hK1 : 0 ≤ K1) (hT : 1 ≤ T)
    (hB : K1 + K2 * P ≤ B) : w * K1 + K2 * (w * (P * T)) ≤ w * (B * T) := by
  have h1 : w * K1 ≤ w * K1 * T := le_mul_of_one_le_right (mul_nonneg hw hK1) hT
  have h2 : w * T * (K1 + K2 * P) ≤ w * T * B :=
    mul_le_mul_of_nonneg_left hB (mul_nonneg hw (by linarith))
  linarith

private lemma combined_inequality_bound_gaussian_theta_transformations {ln P T A w w' d N : ℝ} (hln : ln ≤ P * T) (h_transpose_eq : 0 ≤ A * T)
    (hw' : w' ≤ d) (hw : w ≤ d) (hN : 0 ≤ N) :
    ln + N * (w' * (A * T)) + 2 * (w * (A * T)) ≤ (P + d * A * (N + 2)) * T := by
  have t1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw' h_transpose_eq) hN
  have t2 := mul_le_mul_of_nonneg_right hw h_transpose_eq
  linarith

end Bounds

private def tower_bound_base_gaussian_theta_transformations (N : ℕ) : ℕ := (N + 1) ^ (2 * N)

private def tower_bound_with_polynomial (N : ℕ) : ℕ := tower_bound_base_gaussian_theta_transformations N * (1 + N + N * N)

private def tower_bound_coefficient (c N : ℕ) : ℕ :=
  (N + 1) + (N + 1) * (2 * (c * (N * N + 1) + (N + 1)) + N * N)

private def tower_bound_total (c N : ℕ) : ℕ := N + tower_bound_with_polynomial N + tower_bound_coefficient c N

private def helper_natural_number_bound (c N : ℕ) : ℕ := N + N * tower_bound_total c N * (3 * N + 6)

private lemma helper_bound_expr_primrec : Primrec fun x : ℕ × ℕ => helper_natural_number_bound x.1 x.2 := by
  have add {f g : ℕ × ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x + g x :=
    Primrec.nat_add.comp hf hg
  have mul {f g : ℕ × ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x * g x :=
    Primrec.nat_mul.comp hf hg
  have hN : Primrec fun x : ℕ × ℕ => x.2 := Primrec.snd
  have hk (k : ℕ) : Primrec fun _ : ℕ × ℕ => k := Primrec.const k
  have hS : Primrec fun x : ℕ × ℕ => tower_bound_base_gaussian_theta_transformations x.2 :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (add hN (hk 1)) (mul (hk 2) hN)
  have hNN : Primrec fun x : ℕ × ℕ => x.2 * x.2 := mul hN hN
  have hN1 : Primrec fun x : ℕ × ℕ => x.2 + 1 := add hN (hk 1)
  have hD : Primrec fun x : ℕ × ℕ => tower_bound_coefficient x.1 x.2 :=
    add hN1 (mul hN1 (add (mul (hk 2) (add (mul Primrec.fst (add hNN (hk 1))) hN1)) hNN))
  have hA : Primrec fun x : ℕ × ℕ => tower_bound_total x.1 x.2 :=
    add (add hN (mul hS (add (add (hk 1) hN) hNN))) hD
  exact add hN (mul (mul hN hA) (add (mul (hk 3) hN) (hk 6)))

private lemma helper_bound_expr_computable {G : ℕ → ℕ} (hG : Computable G) :
    Computable fun N => helper_natural_number_bound (G N) N :=
  helper_bound_expr_primrec.to_comp.comp (Computable.pair hG Computable.id)

private lemma mv_poly_support_card_bound_gaussian_theta_transformations_3 {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) {N : ℕ}
    (h : P.totalDegree ≤ N) : P.support.card ≤ (N + 1) ^ Fintype.card σ := by
  classical
  have hle : ∀ m ∈ P.support, ∀ i, m i ≤ N := fun m hm i =>
    (MvPolynomial.le_degreeOf_of_mem_support i hm).trans
      ((MvPolynomial.degreeOf_le_totalDegree P i).trans h)
  calc P.support.card ≤ (Finset.univ : Finset (σ → Fin (N + 1))).card := by
        refine Finset.card_le_card_of_injOn
          (fun m i => (⟨min (m i) N, by omega⟩ : Fin (N + 1))) (fun _ _ => Finset.mem_univ _) ?_
        intro m hm m' hm' heq
        ext i
        have h1 := hle m (Finset.mem_coe.1 hm) i
        have h2 := hle m' (Finset.mem_coe.1 hm') i
        have h3 := congrArg Fin.val (congrFun heq i)
        simp only at h3
        omega
    _ = (N + 1) ^ Fintype.card σ := by simp

private lemma log_support_coefficient_degree_bound {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) {N : ℕ}
    (hσ : Fintype.card σ ≤ 2 * N) (total_coeff_degree : P.totalDegree ≤ N) (co_intertwining : ∀ a, |P.coeff a| ≤ N) :
    Real.log P.support.card + ∑ m ∈ P.support, Real.log (P.coeff m).natAbs +
      (∑ m ∈ P.support, ∑ i, (m i : ℝ)) * N ≤ (tower_bound_with_polynomial N : ℝ) := by
  have hS : (P.support.card : ℝ) ≤ tower_bound_base_gaussian_theta_transformations N := by
    exact_mod_cast (mv_poly_support_card_bound_gaussian_theta_transformations_3 P total_coeff_degree).trans
      (Nat.pow_le_pow_right (Nat.succ_pos N) hσ)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : Real.log P.support.card ≤ P.support.card := Real.log_le_self (Nat.cast_nonneg _)
  have h2 : ∑ m ∈ P.support, Real.log (P.coeff m).natAbs ≤ P.support.card * (N : ℝ) := by
    refine (Finset.sum_le_card_nsmul _ _ (N : ℝ) fun m _ => ?_).trans (nsmul_eq_mul _ _).le
    have hc : ((P.coeff m).natAbs : ℤ) ≤ N := by rw [Int.natCast_natAbs]; exact co_intertwining m
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast hc)
  have h3 : ∑ m ∈ P.support, ∑ i, (m i : ℝ) ≤ P.support.card * (N : ℝ) := by
    refine (Finset.sum_le_card_nsmul _ _ (N : ℝ) fun m hm => ?_).trans (nsmul_eq_mul _ _).le
    have hd := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)] at hd
    exact_mod_cast hd.trans total_coeff_degree
  have h_g3_fixed := mul_le_mul_of_nonneg_right h3 hN
  have h4 : (P.support.card : ℝ) * N ≤ tower_bound_base_gaussian_theta_transformations N * N := mul_le_mul_of_nonneg_right hS hN
  have h5 : (P.support.card : ℝ) * N * N ≤ tower_bound_base_gaussian_theta_transformations N * N * N :=
    mul_le_mul_of_nonneg_right h4 hN
  have hF : (tower_bound_with_polynomial N : ℝ) = tower_bound_base_gaussian_theta_transformations N * (1 + N + N * N) := by
    simp only [tower_bound_with_polynomial]; push_cast; ring
  rw [hF]
  nlinarith

theorem main_theorem_computable_bound : implies_exists_computable_bound_v3 := by
  rintro ⟨G, h_continuous_on_2, h_charpoly_eval⟩
  refine ⟨fun N => helper_natural_number_bound (G N) N, helper_bound_expr_computable h_continuous_on_2, ?_⟩
  intro 𝒞 N g d bool_prod_fin_succ2 C₀ a₀ α hsize h_g_le_n term_vaptzo hKN h_cover
  obtain ⟨-, -, -, -, -, -, theta_s_le_theta, h_size_component, h_size_comp, -, -, -, h_size_component_2, -, -⟩ := hsize
  have h_finrank_bound_3 := h_charpoly_eval N d term_vaptzo
  set P : ℝ := (N : ℝ) with h_p_def_4
  set C' : ℝ := (G N : ℝ) with h_c_def_6
  have hP : 0 ≤ P := Nat.cast_nonneg N
  have w_lower_bound_p : (C₀ : ℝ) ≤ P := by rw [h_p_def_4]; exact_mod_cast h_cover
  have hC' : 0 ≤ C' := Nat.cast_nonneg _
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_d_le_n : (d : ℝ) ≤ N := by exact_mod_cast term_vaptzo
  have hlg : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith only [moller_character_formula])
  have hK1 : ∀ f, 0 ≤ Real.log (𝒞.W f).support.card +
      ∑ m ∈ (𝒞.W f).support, Real.log ((𝒞.W f).coeff m).natAbs := fun f =>
    add_nonneg (Real.log_natCast_nonneg _) (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
  set h_submodule_expr : ℝ := (tower_bound_with_polynomial N : ℝ) with h_fin_map_exists
  have h_log_card_bound : ∀ f, (Real.log (𝒞.W f).support.card +
      ∑ m ∈ (𝒞.W f).support, Real.log ((𝒞.W f).coeff m).natAbs) +
      (∑ m ∈ (𝒞.W f).support, ∑ i, (m i : ℝ)) * P ≤ h_submodule_expr := fun f =>
    log_support_coefficient_degree_bound (𝒞.W f) (by rw [Fintype.card_sum]; omega) (h_size_component_2 f).1 (h_size_component_2 f).2
  set local_chart_independence_structure : ℝ := Real.log ((d : ℝ) + 1) +
      (d + 1) * (2 * (C' * (d * P + 1) + Real.log ((d : ℝ) + 1)) + d * P) with h_chart_bound_2
  have h_chart_bound : local_chart_independence_structure ≤ tower_bound_coefficient (G N) N := by
    have hl : Real.log ((d : ℝ) + 1) ≤ N + 1 :=
      (Real.log_le_self (by linarith only [moller_character_formula])).trans (by linarith only [h_d_le_n])
    simp only [h_chart_bound_2, h_p_def_4, h_c_def_6, tower_bound_coefficient]
    push_cast
    gcongr
  set A : ℝ := (tower_bound_total (G N) N : ℝ) with ha_def_2
  have h_a_eq : A = P + h_submodule_expr + (tower_bound_coefficient (G N) N : ℝ) := by
    simp only [ha_def_2, tower_bound_total, h_p_def_4, h_fin_map_exists]; push_cast; ring
  have h_w_bound_4 : 0 ≤ h_submodule_expr := Nat.cast_nonneg _
  have h_nonneg_27 : (0 : ℝ) ≤ tower_bound_coefficient (G N) N := Nat.cast_nonneg _
  have shift_span_pair_third : P ≤ A := by rw [h_a_eq]; linarith only [h_w_bound_4, h_nonneg_27]
  have upper_bound_exists : h_submodule_expr ≤ A := by rw [h_a_eq]; linarith only [hP, h_nonneg_27]
  have common_upper_bound : local_chart_independence_structure ≤ A := by rw [h_a_eq]; linarith only [hP, h_w_bound_4, h_chart_bound]
  have hA : 0 ≤ A := hP.trans shift_span_pair_third
  have hcard : (Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) : ℝ) + 2 ≤ 3 * N + 6 := by
    have : Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) + 2 ≤ 3 * N + 6 := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    exact_mod_cast this
  have hconst : P + d * A * (Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) + 2) ≤
      (helper_natural_number_bound (G N) N : ℝ) := by
    have e : (helper_natural_number_bound (G N) N : ℝ) = P + N * A * (3 * N + 6) := by
      simp only [helper_natural_number_bound, h_p_def_4, ha_def_2]; push_cast; ring
    rw [e]
    linarith only [mul_le_mul (mul_le_mul_of_nonneg_right h_d_le_n hA) hcard (by positivity)
      (by positivity)]
  intro L L' _ _ _ _ _ t y D n cone_satisfaction_2 hvalid hbdd log_height_from_proj h_log_height_bound_4 hx hG hn log_le_log_height
  beta_reduce
  classical
  have left_kernel_of_one_minus_eps : 0 ≤ normalized_log_height_gaussian_theta_transformations_2 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  generalize ht_def : normalized_log_height_gaussian_theta_transformations_2 t + 1 = T at *
  have hT : 1 ≤ T := by linarith only [left_kernel_of_one_minus_eps, ht_def]
  have valuation_subring_integral_2 : 0 ≤ T := by linarith only [hT]
  have h_transpose_eq : 0 ≤ A * T := mul_nonneg hA valuation_subring_integral_2
  have wronskian_vanishing_membership : 0 ≤ P * T := mul_nonneg hP valuation_subring_integral_2
  have h_finrank_le_3 : finrank ℚ L' ≤ d := cone_satisfaction_2.1
  have h_witness_20 : finrank ℚ L ≤ finrank ℚ L' := by
    rw [← Module.finrank_mul_finrank ℚ L L']
    exact Nat.le_mul_of_pos_right _ finrank_pos
  have h_wd_eq : finrank ℚ L ≤ d := h_witness_20.trans h_finrank_le_3
  have h_finrank_le : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast h_finrank_le_3
  have hwr : (finrank ℚ L : ℝ) ≤ d := by exact_mod_cast h_wd_eq
  have hw' : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
  have hw : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have h_intro_10 : C₀ * T ≤ P * T := mul_le_mul_of_nonneg_right w_lower_bound_p valuation_subring_integral_2
  have finrank_bound_2 : (finrank ℚ L' : ℝ) * (P * T) ≤ finrank ℚ L' * (A * T) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right shift_span_pair_third valuation_subring_integral_2) hw'
  have hxH : ∀ v, logHeight₁ (D.lift_to_away_den t y v) ≤ finrank ℚ L' * (P * T) := fun v =>
    logHeight_pair_bound ((hx v).trans h_intro_10)
  have hGH : logHeight₁ D.G ≤ finrank ℚ L' * (P * T) := logHeight_pair_bound (hG.trans h_intro_10)
  have log_height_bound_8 : logHeight₁ D.sc_nnreal ≤ finrank ℚ L * (P * T) :=
    logHeight_pair_bound (h_log_height_bound_4.trans h_intro_10)
  have log_height_bound_5 : ∀ f, logHeight₁ (MvPolynomial.aeval (D.lift_to_away_den t y) (𝒞.W f)) ≤
      finrank ℚ L' * (A * T) := fun f =>
    (logHeight_aeval_multivariate_bound (𝒞.W f) (D.lift_to_away_den t y) _ hxH).trans
      (linear_inequality_bound_gaussian_theta_transformations hw' (hK1 f) hT ((h_log_card_bound f).trans upper_bound_exists))
  have h_deg : ∀ k, logHeight₁ ((minpoly ℚ D.sc_nnreal).coeff k) ≤
      C' * (finrank ℚ L * (P * T) + 1) := by
    intro k
    have h := (h_finrank_bound_3 L h_wd_eq D.sc_nnreal hvalid.2.1).1 k
    rw [logHeight_swap, ← logHeight₁_eq_logHeight, logHeight_swap,
      ← logHeight₁_eq_logHeight] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [log_height_bound_8]) hC')
  have h_minpoly_height : logHeight₁ (Polynomial.aeval D.sc_nnreal (Polynomial.derivative (minpoly ℚ D.sc_nnreal))) ≤
      finrank ℚ L * (A * T) := by
    have h := (log_height_derivative_minpoly_bound h_wd_eq log_height_bound_8 h_deg (mul_nonneg hw wronskian_vanishing_membership)
      (mul_nonneg hC' (add_nonneg (mul_nonneg hw wronskian_vanishing_membership) zero_le_one))).trans
      (algebraic_inequality_main_gaussian_theta_transformations hw hwr hT hP hC' hlg)
    rw [← h_chart_bound_2] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right common_upper_bound valuation_subring_integral_2) hw)
  have h_ratio_bound_5 : Polynomial.aeval D.sc_nnreal (Polynomial.derivative (minpoly ℚ D.sc_nnreal)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable ℚ D.sc_nnreal).aeval_derivative_ne_zero (minpoly.aeval ℚ D.sc_nnreal)
  have h_min_spec : D.G ≠ 0 := hvalid.2.2.2.1
  have hx0 : D.lift_to_away_den t y (Sum.inl a₀) ≠ 0 := by
    have h : D.lift_to_away_den t y (Sum.inl a₀) = algebraMap L L' (D.s * t a₀) := rfl
    rw [h]
    exact (map_ne_zero _).2 (mul_ne_zero hvalid.2.2.1 cone_satisfaction_2.2.2.2.2.1)
  obtain ⟨f₀, h_w_nonneg⟩ : ∃ f₀, MvPolynomial.aeval (D.lift_to_away_den t y) (𝒞.W f₀) ≠ 0 := by
    let φ : L' →+* ℂ := (IsAlgClosed.lift : L' →ₐ[ℚ] ℂ).toRingHom
    obtain ⟨⟨f₀, hf₀⟩, -⟩ := hbdd.2.2.2.2.2.1 φ
    refine ⟨f₀, fun h => ?_⟩
    have h1 : D.omega t y f₀ = MvPolynomial.aeval (D.lift_to_away_den t y) (𝒞.W f₀) / D.G := rfl
    rw [h, zero_div] at h1
    rw [h1, map_zero, norm_zero] at hf₀
    exact absurd hf₀ (not_le.2 (Real.exp_pos _))
  let e : Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ) → L' :=
    Sum.elim ![D.G, D.G⁻¹, (D.lift_to_away_den t y (Sum.inl a₀))⁻¹,
      (MvPolynomial.aeval (D.lift_to_away_den t y) (𝒞.W f₀))⁻¹]
      (Sum.elim (D.lift_to_away_den t y) fun f => MvPolynomial.aeval (D.lift_to_away_den t y) (𝒞.W f))
  let e₂ : Fin 2 → L := ![Polynomial.aeval D.sc_nnreal (Polynomial.derivative (minpoly ℚ D.sc_nnreal)),
    (Polynomial.aeval D.sc_nnreal (Polynomial.derivative (minpoly ℚ D.sc_nnreal)))⁻¹]
  have heH : ∀ i, logHeight₁ (e i) ≤ finrank ℚ L' * (A * T) := by
    rintro (i | (v | f))
    · fin_cases i
      · exact hGH.trans finrank_bound_2
      · exact (logHeight₁_inv D.G).le.trans (hGH.trans finrank_bound_2)
      · exact (logHeight₁_inv _).le.trans ((hxH _).trans finrank_bound_2)
      · exact (logHeight₁_inv _).le.trans (log_height_bound_5 f₀)
    · exact (hxH v).trans finrank_bound_2
    · exact log_height_bound_5 f
  have h_log_height_bound_9 : ∀ i, logHeight₁ (e₂ i) ≤ finrank ℚ L * (A * T) := by
    intro i
    fin_cases i
    · exact h_minpoly_height
    · exact (logHeight₁_inv _).le.trans h_minpoly_height
  refine ⟨(n.natAbs.primeFactors ∪ Finset.univ.biUnion fun i => denominator_prime_factors (e i)) ∪
    Finset.univ.biUnion fun i => denominator_prime_factors (e₂ i), ?_, ?_, ?_⟩
  · intro q hq
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hq
    rcases hq with (h | ⟨i, h⟩) | ⟨i, h⟩ <;> exact Nat.prime_of_mem_primeFactors h
  · unfold table_data.good_outside_finset table_data.unimodular_at_prime table_data.integral_at_prime
    refine ⟨fun q hq ext_implies_cohomological_dimension_growth_bound => ?_, fun q hq q_in_set => ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Nat.mem_primeFactors.2 ⟨hq, Int.natCast_dvd.1 ext_implies_cohomological_dimension_growth_bound, Int.natAbs_ne_zero.2 hn.ne'⟩))
    have hE : ∀ i, q ∉ denominator_prime_factors (e i) := fun i h => q_in_set (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩)))
    have h_prob_indep_bound : ∀ i, q ∉ denominator_prime_factors (e₂ i) := fun i h => q_in_set (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩))
    have boolean_component_weight : ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal → ∀ i,
        w.valuation L' (e i) ≤ 1 := fun w hw i => valuation_bound_outside_denominator_primes w hq hw (hE i)
    have hv₂ : ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal → ∀ i,
        w.valuation L' (algebraMap L L' (e₂ i)) ≤ 1 := fun w hw i =>
      valuation_bound_extension_gaussian_theta_transformations w hq hw (h_prob_indep_bound i)
    refine ⟨fun w hw => ⟨?_, ?_⟩, fun w hw => ⟨fun a => boolean_component_weight w hw (Sum.inr (Sum.inl (Sum.inl a))),
      a₀, ?_⟩, fun j w hw => boolean_component_weight w hw (Sum.inr (Sum.inl (Sum.inr j))),
      fun w hw => ⟨fun f => boolean_component_weight w hw (Sum.inr (Sum.inr f)), f₀, ?_⟩⟩
    · refine valuation_eq_one_if_inverse_bounded w ((map_ne_zero _).2 h_ratio_bound_5) (hv₂ w hw 0) ?_
      rw [← map_inv₀]
      exact hv₂ w hw 1
    · exact valuation_eq_one_if_inverse_bounded w h_min_spec (boolean_component_weight w hw (Sum.inl 0)) (boolean_component_weight w hw (Sum.inl 1))
    · exact valuation_eq_one_if_inverse_bounded w hx0 (boolean_component_weight w hw (Sum.inr (Sum.inl (Sum.inl a₀))))
        (boolean_component_weight w hw (Sum.inl 2))
    · exact valuation_eq_one_if_inverse_bounded w h_w_nonneg (boolean_component_weight w hw (Sum.inr (Sum.inr f₀))) (boolean_component_weight w hw (Sum.inl 3))
  · have h_log_inverse_eq : ∀ q : ℕ, 0 ≤ Real.log q := fun q => Real.log_natCast_nonneg q
    have s1 := finset_union_sum_subadditive
      (s := n.natAbs.primeFactors ∪ Finset.univ.biUnion fun i => denominator_prime_factors (e i))
      (t := Finset.univ.biUnion fun i => denominator_prime_factors (e₂ i)) h_log_inverse_eq
    have s2 := finset_union_sum_subadditive (s := n.natAbs.primeFactors)
      (t := Finset.univ.biUnion fun i => denominator_prime_factors (e i)) h_log_inverse_eq
    have main_theorem_chain_2_main_implication_chains := finset_biUnion_sum_subadditive Finset.univ (fun i => denominator_prime_factors (e i)) h_log_inverse_eq
    have main_theorem_chain_3_main_implication_chains := finset_biUnion_sum_subadditive Finset.univ (fun i => denominator_prime_factors (e₂ i)) h_log_inverse_eq
    have hypotheses_implication_chain : ∑ q ∈ n.natAbs.primeFactors, Real.log q ≤ Real.log n := by
      have := sum_prime_factors_log_bound (Int.natAbs_ne_zero.2 hn.ne')
      rwa [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hn)] at this
    have e6_weight_finset : ∑ i, ∑ q ∈ denominator_prime_factors (e i), Real.log q ≤
        Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) * (finrank ℚ L' * (A * T)) := by
      refine (Finset.sum_le_sum fun i _ => (log_prime_factors_le_log_height (e i)).trans (heH i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have e7_weight_finset : ∑ i, ∑ q ∈ denominator_prime_factors (e₂ i), Real.log q ≤ 2 * (finrank ℚ L * (A * T)) := by
      refine (Finset.sum_le_sum fun i _ => (log_prime_factors_le_log_height (e₂ i)).trans (h_log_height_bound_9 i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have h_combined_bound := combined_inequality_bound_gaussian_theta_transformations (log_le_log_height.trans h_intro_10) h_transpose_eq h_finrank_le hwr
      (Nat.cast_nonneg (Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ))))
    have h_shift_result := mul_le_mul_of_nonneg_right hconst valuation_subring_integral_2
    linarith only [s1, s2, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains, hypotheses_implication_chain, e6_weight_finset, e7_weight_finset, h_combined_bound, h_shift_result]

end bounded_height_framework.gaussian_theta_transformations
