import Proofs.height_data_and_rules

namespace multivariate_polynomial_homogeneous

open bounded_height_framework (negation_vector)

private theorem floor_nonneg_2 (x : ℤ) : 0 ≤ negation_vector x := Real.log_nonneg (le_max_left _ _)

private theorem log_abs_monotone {x y : ℤ} (h : |x| ≤ |y|) : negation_vector x ≤ negation_vector y := by
  unfold bounded_height_framework.negation_vector
  exact Real.log_le_log (by positivity) (max_le_max le_rfl (by exact_mod_cast h))

private theorem abs_log_mul_le_add (x y : ℤ) : negation_vector (x * y) ≤ negation_vector x + negation_vector y := by
  unfold bounded_height_framework.negation_vector
  rw [← Real.log_mul (by positivity) (by positivity)]
  gcongr
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

private theorem log_abs_nat_eq_log {n : ℕ} (hn : 1 ≤ n) : negation_vector (n : ℤ) = Real.log n := by
  unfold bounded_height_framework.negation_vector
  rw [Int.cast_natCast, abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hn)]

private theorem abs_le_of_dvd {x y : ℤ} (h : x ∣ y) (hy : y ≠ 0) : |x| ≤ |y| :=
  Int.le_of_dvd (abs_pos.mpr hy) ((abs_dvd_abs _ _).mpr h)

private theorem log_abs_le_of_dvd {x y : ℤ} (h : x ∣ y) (hy : y ≠ 0) : negation_vector x ≤ negation_vector y :=
  log_abs_monotone (abs_le_of_dvd h hy)

private theorem log_eq_sum_factorization (n : ℕ) :
    (Function.support fun q : Nat.Primes =>
        (n.factorization q : ℝ) * Real.log (q : ℕ)).Finite ∧
      ∑ᶠ q : Nat.Primes, (n.factorization q : ℝ) * Real.log (q : ℕ) = Real.log n := by
  have hs : (Function.support fun q : Nat.Primes => (n.factorization q : ℝ) * Real.log (q : ℕ))
      ⊆ ↑(n.primeFactors.preimage (fun q : Nat.Primes => (q : ℕ))
        Subtype.val_injective.injOn) := by
    intro q hq
    rw [Finset.mem_coe]
    refine Finset.mem_preimage.mpr ?_
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    intro h0
    exact hq (by simp [h0])
  refine ⟨(Finset.finite_toSet _).subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs]
  refine (Finset.sum_preimage (fun q : Nat.Primes => (q : ℕ)) n.primeFactors _
    (fun p : ℕ => (n.factorization p : ℝ) * Real.log p)
    fun p hp hr => (hr ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, rfl⟩).elim).trans ?_
  rw [Real.log_nat_eq_sum_factorization n, Finsupp.sum, Nat.support_factorization]

private def bezout_coeff_a_multivariate_polynomial_homogeneous (m : ℤ) (n : ℕ) : ℤ := Int.gcdA m n % n

private def bezout_coeff_b_multivariate_polynomial_homogeneous (m : ℤ) (n : ℕ) : ℤ := Int.gcdB m n + Int.gcdA m n / n * m

private theorem bezout_coeff_properties {m : ℤ} {n : ℕ} (hm : m ≠ 0) (hn : 0 < n) (h : IsCoprime m n) :
    bezout_coeff_a_multivariate_polynomial_homogeneous m n * m + bezout_coeff_b_multivariate_polynomial_homogeneous m n * n = 1 ∧ 0 ≤ bezout_coeff_a_multivariate_polynomial_homogeneous m n ∧
      bezout_coeff_a_multivariate_polynomial_homogeneous m n < n ∧ |bezout_coeff_b_multivariate_polynomial_homogeneous m n| ≤ |m| := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h1 : (1 : ℤ) = m * Int.gcdA m n + n * Int.gcdB m n := by
    rw [← Int.gcd_eq_gcd_ab, Int.isCoprime_iff_gcd_eq_one.mp h, Nat.cast_one]
  have h2 : Int.gcdA m n % n + n * (Int.gcdA m n / n) = Int.gcdA m n := by
    rw [Int.emod_def]
    ring
  have h_last_bound : 0 ≤ bezout_coeff_a_multivariate_polynomial_homogeneous m n := Int.emod_nonneg _ hn'.ne'
  have l_ne_one : bezout_coeff_a_multivariate_polynomial_homogeneous m n < n := Int.emod_lt_of_pos _ hn'
  have hsum : bezout_coeff_a_multivariate_polynomial_homogeneous m n * m + bezout_coeff_b_multivariate_polynomial_homogeneous m n * n = 1 := by
    unfold bezout_coeff_a_multivariate_polynomial_homogeneous bezout_coeff_b_multivariate_polynomial_homogeneous
    linear_combination m * h2 - h1
  refine ⟨hsum, h_last_bound, l_ne_one, ?_⟩
  have hM : 1 ≤ |m| := Int.one_le_abs hm
  have hm1 := le_abs_self m
  have exponential_inverse_for_level_two := neg_abs_le m
  have p1 : 0 ≤ bezout_coeff_a_multivariate_polynomial_homogeneous m n * (|m| + m) := mul_nonneg h_last_bound (by linarith)
  have p2 : 0 ≤ bezout_coeff_a_multivariate_polynomial_homogeneous m n * (|m| - m) := mul_nonneg h_last_bound (by linarith)
  have two_pow_le_ack_three : 0 ≤ ((n : ℤ) - 1 - bezout_coeff_a_multivariate_polynomial_homogeneous m n) * |m| := mul_nonneg (by linarith) (by linarith)
  rw [abs_le]
  constructor
  · by_contra! hc
    have pow_four_le_two_pow : 0 ≤ (-|m| - 1 - bezout_coeff_b_multivariate_polynomial_homogeneous m n) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith
  · by_contra! hc
    have pow_four_le_two_pow : 0 ≤ (bezout_coeff_b_multivariate_polynomial_homogeneous m n - |m| - 1) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith

section section_name_22

variable {φ : Type} (cls : Nat.Primes → φ) (a : φ → ℤ) (b : ℤ) (f : φ)

open Classical in
private noncomputable def common_prime_factorization : ℕ →₀ ℕ :=
  ((a f).natAbs.factorization - b.natAbs.factorization).filter
    fun p => ∃ h : p.Prime, cls ⟨p, h⟩ = f

private noncomputable def common_factor_product : ℕ := (common_prime_factorization cls a b f).prod (· ^ ·)

private noncomputable def reduced_a : ℤ := a f / (common_factor_product cls a b f : ℤ)

private noncomputable def reduced_gcd : ℕ := Int.gcd (reduced_a cls a b f) b

private noncomputable def final_reduced_a : ℤ := reduced_a cls a b f / (reduced_gcd cls a b f : ℤ)

private noncomputable def final_reduced_b : ℤ := b / (reduced_gcd cls a b f : ℤ)

variable {cls a b f}

private theorem support_implies_cls_eq {p : ℕ} (hp : p ∈ (common_prime_factorization cls a b f).support) :
    ∃ h : p.Prime, cls ⟨p, h⟩ = f := by
  classical
  unfold common_prime_factorization at hp
  rw [Finsupp.support_filter, Finset.mem_filter] at hp
  exact hp.2

variable (cls a b f)

private theorem factorization_of_common_factor :
    (common_factor_product cls a b f).factorization = common_prime_factorization cls a b f :=
  Nat.prod_pow_factorization_eq_self fun _ hp => (support_implies_cls_eq hp).1

private theorem common_factor_product_positivity : 0 < common_factor_product cls a b f := by
  unfold common_factor_product Finsupp.prod
  exact Finset.prod_pos fun p hp => pow_pos (support_implies_cls_eq hp).1.pos _

private theorem factorization_at_prime (q : Nat.Primes) :
    common_prime_factorization cls a b (cls q) q =
      (a (cls q)).natAbs.factorization q - b.natAbs.factorization q := by
  classical
  unfold common_prime_factorization
  rw [Finsupp.filter_apply_pos _ _ ⟨q.prop, rfl⟩, Finsupp.tsub_apply]

variable {cls a b f}

private theorem common_factor_divides_a (ha : a f ≠ 0) : common_factor_product cls a b f ∣ (a f).natAbs := by
  refine (Nat.factorization_le_iff_dvd (common_factor_product_positivity cls a b f).ne'
    (Int.natAbs_ne_zero.mpr ha)).mp ?_
  rw [factorization_of_common_factor, Finsupp.le_def]
  intro p
  unfold common_prime_factorization
  rw [Finsupp.filter_apply]
  split_ifs
  · exact Nat.sub_le _ _
  · exact Nat.zero_le _

private theorem prime_divisor_properties {p : ℕ} (hp : p.Prime) (h : p ∣ common_factor_product cls a b f) :
    cls ⟨p, hp⟩ = f ∧ b.natAbs.factorization p < (a f).natAbs.factorization p ∧
      (common_factor_product cls a b f).factorization p =
        (a f).natAbs.factorization p - b.natAbs.factorization p := by
  have h1 := hp.factorization_pos_of_dvd (common_factor_product_positivity cls a b f).ne' h
  rw [factorization_of_common_factor] at h1 ⊢
  obtain ⟨_, hc⟩ := support_implies_cls_eq (Finsupp.mem_support_iff.mpr h1.ne')
  classical
  unfold common_prime_factorization at h1 ⊢
  rw [Finsupp.filter_apply_pos _ _ ⟨hp, hc⟩, Finsupp.tsub_apply] at h1 ⊢
  exact ⟨hc, by omega, rfl⟩

private theorem common_factors_coprime_across_classes {f f' : φ} (h : f ≠ f') :
    IsCoprime (common_factor_product cls a b f : ℤ) (common_factor_product cls a b f' : ℤ) :=
  Nat.isCoprime_iff_coprime.mpr (Nat.coprime_of_dvd fun _ hp h1 h2 =>
    h ((prime_divisor_properties hp h1).1.symm.trans (prime_divisor_properties hp h2).1))

private theorem coprime_divisor_construction (d : φ → ℤ) (hb : b ≠ 0) (ha : a f ≠ 0) (bilinear_form_action_on_basis : d f ≠ 0)
    (hd : ∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) :
    let u := common_factor_product cls a b f
    let B := final_reduced_b cls a b f
    0 < (u : ℤ) ∧ final_reduced_a cls a b f * u * b = B * a f ∧
      bezout_coeff_a_multivariate_polynomial_homogeneous (B * d f) u * B * d f + bezout_coeff_b_multivariate_polynomial_homogeneous (B * d f) u * u = 1 ∧
      negation_vector u ≤ negation_vector (a f) ∧ negation_vector (final_reduced_a cls a b f) ≤ negation_vector (a f) ∧ negation_vector B ≤ negation_vector b ∧
      negation_vector (bezout_coeff_a_multivariate_polynomial_homogeneous (B * d f) u) ≤ negation_vector (a f) ∧
      negation_vector (bezout_coeff_b_multivariate_polynomial_homogeneous (B * d f) u) ≤ negation_vector b + negation_vector (d f) + 1 := by
  intro u B
  have hu : 0 < u := common_factor_product_positivity cls a b f
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have hua : (u : ℤ) ∣ a f := Int.ofNat_dvd_left.mpr (common_factor_divides_a ha)
  have h_product_bound : reduced_a cls a b f * u = a f := Int.ediv_mul_cancel hua
  have hg : 0 < reduced_gcd cls a b f := Int.gcd_pos_of_ne_zero_right _ hb
  have hA : final_reduced_a cls a b f * reduced_gcd cls a b f = reduced_a cls a b f :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have hB : B * reduced_gcd cls a b f = b := Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  have h_product_ne_zero_2 : reduced_a cls a b f ≠ 0 := by
    rintro h0
    exact ha (by rw [← h_product_bound, h0, zero_mul])
  have hB0 : B ≠ 0 := by
    rintro h0
    exact hb (by rw [← hB, h0, zero_mul])
  have h_extra_bound_2 : B ∣ b := ⟨_, hB.symm⟩
  have hcop : IsCoprime (B * d f) (u : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpu pm_intertwining => ?_)
    obtain ⟨hc, hlt, valuation_bound_estimate_discriminant_solution_decomposition⟩ := prime_divisor_properties hp hpu
    change u.factorization p = _ at valuation_bound_estimate_discriminant_solution_decomposition
    rw [Int.natAbs_mul] at pm_intertwining
    rcases (Nat.Prime.dvd_mul hp).mp pm_intertwining with h_not_in_ball | hpd
    · have e1 := congrArg (· p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr h_product_ne_zero_2) hu.ne')
      have e2 := congrArg (· p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr hB0) hg.ne')
      have eval_rename_sum_inr_eq_aeval_map := congrArg (· p) (Nat.factorization_gcd (Int.natAbs_ne_zero.mpr h_product_ne_zero_2)
        (Int.natAbs_ne_zero.mpr hb))
      have h_nat_abs_product : (reduced_a cls a b f).natAbs * u = (a f).natAbs := by
        rw [← h_product_bound, Int.natAbs_mul, Int.natAbs_natCast]
      have h_polarization : B.natAbs * reduced_gcd cls a b f = b.natAbs := by
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hB
      simp only [Finsupp.add_apply, Finsupp.inf_apply] at e1 e2 eval_rename_sum_inr_eq_aeval_map
      rw [h_nat_abs_product] at e1
      rw [h_polarization] at e2
      have bounded_rational_projection_from_linear_map := hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr hB0) h_not_in_ball
      have bounded_height_and_index_main_implication : min ((reduced_a cls a b f).natAbs.factorization p)
          (b.natAbs.factorization p) = (reduced_gcd cls a b f).factorization p := eval_rename_sum_inr_eq_aeval_map.symm
      omega
    · exact hd ⟨p, hp⟩ (by rw [hc]; exact Int.ofNat_dvd_left.mpr hpd)
  obtain ⟨hbz, h_last_bound, l_ne_one, h_mu_bound_2⟩ := bezout_coeff_properties (mul_ne_zero hB0 bilinear_form_action_on_basis) hu hcop
  have w_prime_exists : (u : ℤ) ≤ |a f| := (abs_of_pos hu').symm ▸ abs_le_of_dvd hua ha
  refine ⟨hu', ?_, by linear_combination hbz, log_abs_le_of_dvd hua ha,
    log_abs_le_of_dvd ⟨reduced_gcd cls a b f * u, by linear_combination -h_product_bound - (u : ℤ) * hA⟩ ha,
    log_abs_le_of_dvd h_extra_bound_2 hb, log_abs_monotone (by rw [abs_of_nonneg h_last_bound]; linarith), ?_⟩
  · apply mul_right_cancel₀ (Int.natCast_ne_zero.mpr hg.ne')
    linear_combination ((u : ℤ) * b) * hA - a f * hB + b * h_product_bound
  · calc negation_vector (bezout_coeff_b_multivariate_polynomial_homogeneous (B * d f) u) ≤ negation_vector (B * d f) := log_abs_monotone h_mu_bound_2
      _ ≤ negation_vector B + negation_vector (d f) := abs_log_mul_le_add _ _
      _ ≤ negation_vector b + negation_vector (d f) + 1 := by linarith [log_abs_le_of_dvd h_extra_bound_2 hb]

private theorem padic_val_log_bound_multivariate_polynomial_homogeneous [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0)
    (q : Nat.Primes) :
    (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, ((common_factor_product cls a b f).factorization q : ℝ) * Real.log (q : ℕ) := by
  have := Fact.mk q.prop
  have nonvanishing_log_representation : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.prop.one_lt.le)
  have boolean_component_weight : padicValRat q ((a (cls q) : ℚ) / b) =
      ((a (cls q)).natAbs.factorization q : ℤ) - (b.natAbs.factorization q : ℤ) := by
    rw [padicValRat.div (Int.cast_ne_zero.mpr (ha _)) (Int.cast_ne_zero.mpr hb),
      padicValRat.of_int, padicValRat.of_int, Nat.factorization_def _ q.prop,
      Nat.factorization_def _ q.prop]
    rfl
  calc (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)
      = (((a (cls q)).natAbs.factorization q : ℝ) - (b.natAbs.factorization q : ℝ)) *
          Real.log (q : ℕ) := by rw [boolean_component_weight]; push_cast; ring
    _ ≤ ((common_factor_product cls a b (cls q)).factorization q : ℝ) * Real.log (q : ℕ) := by
        gcongr
        rw [factorization_of_common_factor, factorization_at_prime]
        rcases le_total (b.natAbs.factorization q) ((a (cls q)).natAbs.factorization q) with h | h
        · rw [Nat.cast_sub h]
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]
          exact_mod_cast h
    _ ≤ ∑ f, ((common_factor_product cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
        Finset.single_le_sum (f := fun f => ((common_factor_product cls a b f).factorization q : ℝ) *
          Real.log (q : ℕ)) (fun f _ => mul_nonneg (Nat.cast_nonneg _) nonvanishing_log_representation) (Finset.mem_univ _)

private theorem sum_padic_val_log_bound_multivariate_polynomial_homogeneous [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0) :
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, negation_vector (common_factor_product cls a b f : ℤ) := by
  have hfin f := (log_eq_sum_factorization (common_factor_product cls a b f)).1
  by_cases hT : (Function.support fun q : Nat.Primes =>
      (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)).Finite
  · have hR : (Function.support fun q : Nat.Primes =>
        ∑ f, ((common_factor_product cls a b f).factorization q : ℝ) * Real.log (q : ℕ)).Finite := by
      refine (Set.finite_iUnion hfin).subset fun q hq => ?_
      by_contra h
      simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at h
      exact hq (Finset.sum_eq_zero fun f _ => h f)
    calc _ ≤ ∑ᶠ q : Nat.Primes, ∑ f,
            ((common_factor_product cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_le_finsum hT hR (padic_val_log_bound_multivariate_polynomial_homogeneous hb ha)
      _ = ∑ f, ∑ᶠ q : Nat.Primes,
            ((common_factor_product cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_sum_comm _ _ fun f _ => hfin f
      _ = ∑ f, negation_vector (common_factor_product cls a b f : ℤ) := Finset.sum_congr rfl fun f _ => by
          rw [(log_eq_sum_factorization _).2,
            log_abs_nat_eq_log (common_factor_product_positivity cls a b f)]
  · rw [finsum_of_infinite_support hT]
    exact Finset.sum_nonneg fun f _ => floor_nonneg_2 _

end section_name_22

theorem prime_product_height_bound {φ : Type} [Fintype φ] (cls : Nat.Primes → φ) {a d : φ → ℤ} {b : ℤ}
    (hb : b ≠ 0) (block_sign_matrix : ∀ f, a f ≠ 0 ∧ d f ≠ 0)
    (hd : ∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) :
    ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧
        lam f * B f * d f + mu f * u f = 1 ∧ negation_vector (u f) ≤ negation_vector (a f) ∧ negation_vector (A f) ≤ negation_vector (a f) ∧
        negation_vector (B f) ≤ negation_vector b ∧ negation_vector (lam f) ≤ negation_vector (a f) ∧ negation_vector (mu f) ≤ negation_vector b + negation_vector (d f) + 1) ∧
      Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
      ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
        ∑ f, negation_vector (u f) :=
  ⟨fun f => common_factor_product cls a b f, final_reduced_a cls a b, final_reduced_b cls a b,
    fun f => bezout_coeff_a_multivariate_polynomial_homogeneous (final_reduced_b cls a b f * d f) (common_factor_product cls a b f),
    fun f => bezout_coeff_b_multivariate_polynomial_homogeneous (final_reduced_b cls a b f * d f) (common_factor_product cls a b f),
    fun f => coprime_divisor_construction d hb (block_sign_matrix f).1 (block_sign_matrix f).2 hd, fun _ _ h => common_factors_coprime_across_classes h,
    sum_padic_val_log_bound_multivariate_polynomial_homogeneous hb fun f => (block_sign_matrix f).1⟩

end multivariate_polynomial_homogeneous
