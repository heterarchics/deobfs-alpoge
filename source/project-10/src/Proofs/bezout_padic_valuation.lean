module
public import Proofs.diophantine_approximation_2

@[expose] public section

open scoped BigOperators
noncomputable section

namespace bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.bezout_coefficients_and_padic_valuation

variable {φ : Type} (cls : Nat.Primes → φ) (a : φ → ℤ) (b : ℤ) (f : φ)

theorem valuation_nonneg_witt_vector_weight_filtration (x : ℤ) : 0 ≤ negation_vector x := Real.log_nonneg (le_max_left _ _)

theorem monotone_of_abs_le {x y : ℤ} (h : |x| ≤ |y|) : negation_vector x ≤ negation_vector y := by
  unfold negation_vector
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  apply max_le_max le_rfl
  rw [← Int.cast_abs, ← Int.cast_abs]
  exact_mod_cast h

theorem p_adic_mul_le_add (x y : ℤ) : negation_vector (x * y) ≤ negation_vector x + negation_vector y := by
  unfold negation_vector
  have h1 : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  rw [← Real.log_mul (by linarith) (by linarith)]
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le h1 h2)
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by linarith))

theorem v_eq_log_nat {n : ℕ} (hn : 1 ≤ n) : negation_vector (n : ℤ) = Real.log n := by
  unfold negation_vector
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Int.cast_natCast, abs_of_nonneg (by positivity), max_eq_right h]

theorem divisor_abs_bound {x y : ℤ} (h : x ∣ y) (hy : y ≠ 0) : |x| ≤ |y| :=
  Int.le_of_dvd (abs_pos.mpr hy) ((abs_dvd_abs _ _).mpr h)

theorem log_factorization_sum {n : ℕ} (hn : n ≠ 0) :
    (Function.support fun q : Nat.Primes => (n.factorization q : ℝ) * Real.log (q : ℕ)).Finite ∧
      ∑ᶠ q : Nat.Primes, (n.factorization q : ℝ) * Real.log (q : ℕ) = Real.log n := by
  have hs : (Function.support fun q : Nat.Primes => (n.factorization q : ℝ) * Real.log (q : ℕ)) ⊆
      ↑(n.primeFactors.preimage (fun q : Nat.Primes => (q : ℕ)) (Function.Injective.injOn (f := fun q : Nat.Primes => (q : ℕ)) fun _ _ h => Subtype.ext h)) := by
    intro q hq
    rw [Finset.mem_coe]
    refine Finset.mem_preimage.mpr ?_
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    intro h0
    apply hq
    simp [h0]
  refine ⟨(Finset.finite_toSet _).subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs]
  refine (Finset.sum_preimage (fun q : Nat.Primes => (q : ℕ)) n.primeFactors _
    (fun p : ℕ => (n.factorization p : ℝ) * Real.log p)
    fun p hp hr => (hr ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, rfl⟩).elim).trans ?_
  rw [Real.log_nat_eq_sum_factorization n, Finsupp.sum, Nat.support_factorization]

def bezout_coeff_a_bezout_coefficients_and_padic_valuation (m : ℤ) (n : ℕ) : ℤ := Int.gcdA m n % n

def bezout_coeff_b_bezout_coefficients_and_padic_valuation (m : ℤ) (n : ℕ) : ℤ := Int.gcdB m n + Int.gcdA m n / n * m

theorem bezout_properties {m : ℤ} {n : ℕ} (hm : m ≠ 0) (hn : 0 < n) (h : IsCoprime m n) :
    bezout_coeff_a_bezout_coefficients_and_padic_valuation m n * m + bezout_coeff_b_bezout_coefficients_and_padic_valuation m n * n = 1 ∧ 0 ≤ bezout_coeff_a_bezout_coefficients_and_padic_valuation m n ∧ bezout_coeff_a_bezout_coefficients_and_padic_valuation m n < n ∧
      |bezout_coeff_b_bezout_coefficients_and_padic_valuation m n| ≤ |m| := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h1 : (1 : ℤ) = m * Int.gcdA m n + n * Int.gcdB m n := by
    rw [← Int.gcd_eq_gcd_ab, Int.isCoprime_iff_gcd_eq_one.mp h, Nat.cast_one]
  have h2 : Int.gcdA m n % n + n * (Int.gcdA m n / n) = Int.gcdA m n := by
    first
      | exact Int.emod_add_mul_ediv _ _
      | exact Int.h_int_lemma _ _
      | (rw [Int.emod_def]; ring)
  have h_last_bound : 0 ≤ bezout_coeff_a_bezout_coefficients_and_padic_valuation m n := Int.emod_nonneg _ hn'.ne'
  have l_ne_one : bezout_coeff_a_bezout_coefficients_and_padic_valuation m n < n := Int.emod_lt_of_pos _ hn'
  have hsum : bezout_coeff_a_bezout_coefficients_and_padic_valuation m n * m + bezout_coeff_b_bezout_coefficients_and_padic_valuation m n * n = 1 := by
    unfold bezout_coeff_a_bezout_coefficients_and_padic_valuation bezout_coeff_b_bezout_coefficients_and_padic_valuation
    linear_combination m * h2 - h1
  refine ⟨hsum, h_last_bound, l_ne_one, ?_⟩
  have hM : 1 ≤ |m| := Int.one_le_abs hm
  have hm1 := le_abs_self m
  have exponential_inverse_for_level_two := neg_abs_le m
  have p1 : 0 ≤ bezout_coeff_a_bezout_coefficients_and_padic_valuation m n * (|m| + m) := mul_nonneg h_last_bound (by linarith)
  have p2 : 0 ≤ bezout_coeff_a_bezout_coefficients_and_padic_valuation m n * (|m| - m) := mul_nonneg h_last_bound (by linarith)
  have two_pow_le_ack_three : 0 ≤ ((n : ℤ) - 1 - bezout_coeff_a_bezout_coefficients_and_padic_valuation m n) * |m| := mul_nonneg (by linarith) (by linarith)
  rw [abs_le]
  constructor
  · by_contra hc
    push_neg at hc
    have pow_four_le_two_pow : 0 ≤ (-|m| - 1 - bezout_coeff_b_bezout_coefficients_and_padic_valuation m n) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith
  · by_contra hc
    push_neg at hc
    have pow_four_le_two_pow : 0 ≤ (bezout_coeff_b_bezout_coefficients_and_padic_valuation m n - |m| - 1) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith

open Classical in
def common_class_primes : ℕ →₀ ℕ :=
  ((a f).natAbs.factorization - b.natAbs.factorization).filter fun p => ∃ h : p.Prime, cls ⟨p, h⟩ = f

def class_product : ℕ := (common_class_primes cls a b f).prod (· ^ ·)

def quotient_by_class : ℤ := a f / (class_product cls a b f : ℤ)

def gcd_quotient_b : ℕ := Int.gcd (quotient_by_class cls a b f) b

def reduce_a_x : ℤ := quotient_by_class cls a b f / (gcd_quotient_b cls a b f : ℤ)

def reduce_b_x : ℤ := b / (gcd_quotient_b cls a b f : ℤ)

variable {cls a b f}

theorem support_prime_class {p : ℕ} (hp : p ∈ (common_class_primes cls a b f).support) :
    ∃ h : p.Prime, cls ⟨p, h⟩ = f := by
  classical
  unfold common_class_primes at hp
  rw [Finsupp.support_filter, Finset.mem_filter] at hp
  exact hp.2

variable (cls a b f)

theorem class_product_factorization : (class_product cls a b f).factorization = common_class_primes cls a b f :=
  Nat.prod_pow_factorization_eq_self fun _ hp => (support_prime_class hp).1

theorem factor_positive : 0 < class_product cls a b f := by
  unfold class_product Finsupp.prod
  exact Finset.prod_pos fun p hp => pow_pos (support_prime_class hp).1.pos _

theorem padic_val_cls_eq_factorization_diff (q : Nat.Primes) :
    common_class_primes cls a b (cls q) q = (a (cls q)).natAbs.factorization q - b.natAbs.factorization q := by
  unfold common_class_primes
  rw [Finsupp.filter_apply, if_pos ⟨q.prop, rfl⟩, Finsupp.tsub_apply]

variable {cls a b f}

theorem factor_divides_m (ha : a f ≠ 0) : class_product cls a b f ∣ (a f).natAbs := by
  refine (Nat.factorization_le_iff_dvd (factor_positive cls a b f).ne' (Int.natAbs_ne_zero.mpr ha)).mp ?_
  rw [class_product_factorization, Finsupp.le_def]
  intro p
  unfold common_class_primes
  rw [Finsupp.filter_apply]
  split_ifs
  · rw [Finsupp.tsub_apply]
    exact Nat.sub_le _ _
  · exact Nat.zero_le _

theorem prime_factor_characterization {p : ℕ} (hp : p.Prime) (h : p ∣ class_product cls a b f) :
    cls ⟨p, hp⟩ = f ∧ b.natAbs.factorization p < (a f).natAbs.factorization p ∧
      (class_product cls a b f).factorization p = (a f).natAbs.factorization p - b.natAbs.factorization p := by
  have h1 := hp.factorization_pos_of_dvd (factor_positive cls a b f).ne' h
  rw [class_product_factorization] at h1 ⊢
  obtain ⟨_, hc⟩ := support_prime_class (Finsupp.mem_support_iff.mpr h1.ne')
  unfold common_class_primes at h1 ⊢
  rw [Finsupp.filter_apply, if_pos ⟨hp, hc⟩, Finsupp.tsub_apply] at h1 ⊢
  exact ⟨hc, by omega, rfl⟩

theorem spec (d : φ → ℤ) (hb : b ≠ 0) (ha : a f ≠ 0) (bilinear_form_action_on_basis : d f ≠ 0)
    (hd : ∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) :
    0 < (class_product cls a b f : ℤ) ∧
      reduce_a_x cls a b f * class_product cls a b f * b = reduce_b_x cls a b f * a f ∧
      bezout_coeff_a_bezout_coefficients_and_padic_valuation (reduce_b_x cls a b f * d f) (class_product cls a b f) * reduce_b_x cls a b f * d f +
          bezout_coeff_b_bezout_coefficients_and_padic_valuation (reduce_b_x cls a b f * d f) (class_product cls a b f) * class_product cls a b f = 1 ∧
      negation_vector (class_product cls a b f) ≤ negation_vector (a f) ∧ negation_vector (reduce_a_x cls a b f) ≤ negation_vector (a f) ∧
      negation_vector (reduce_b_x cls a b f) ≤ negation_vector b ∧
      negation_vector (bezout_coeff_a_bezout_coefficients_and_padic_valuation (reduce_b_x cls a b f * d f) (class_product cls a b f)) ≤ negation_vector (a f) ∧
      negation_vector (bezout_coeff_b_bezout_coefficients_and_padic_valuation (reduce_b_x cls a b f * d f) (class_product cls a b f)) ≤ negation_vector b + negation_vector (d f) + 1 := by
  have hu := factor_positive cls a b f
  have hu' : (0 : ℤ) < class_product cls a b f := by exact_mod_cast hu
  have h_dvd_a_f : (class_product cls a b f : ℤ) ∣ a f := Int.ofNat_dvd_left.mpr (factor_divides_m ha)
  have h_product_bound : quotient_by_class cls a b f * class_product cls a b f = a f := Int.ediv_mul_cancel h_dvd_a_f
  have hg : 0 < gcd_quotient_b cls a b f := Int.gcd_pos_of_ne_zero_right _ hb
  have hg' : ((gcd_quotient_b cls a b f : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hA : reduce_a_x cls a b f * gcd_quotient_b cls a b f = quotient_by_class cls a b f :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have hB : reduce_b_x cls a b f * gcd_quotient_b cls a b f = b := Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  have h_product_ne_zero_2 : quotient_by_class cls a b f ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at h_product_bound
    exact ha h_product_bound.symm
  have hB0 : reduce_b_x cls a b f ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hB
    exact hb hB.symm
  have heq : reduce_a_x cls a b f * class_product cls a b f * b = reduce_b_x cls a b f * a f := by
    apply mul_right_cancel₀ hg'
    linear_combination ((class_product cls a b f : ℤ) * b) * hA - a f * hB + b * h_product_bound
  have hcop : IsCoprime (reduce_b_x cls a b f * d f) (class_product cls a b f : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpu pm_intertwining => ?_)
    obtain ⟨hc, hlt, valuation_bound_estimate_discriminant_solution_decomposition⟩ := prime_factor_characterization hp hpu
    rw [Int.natAbs_mul] at pm_intertwining
    rcases (Nat.Prime.dvd_mul hp).mp pm_intertwining with h_not_in_ball | hpd
    ·
      have e1 := congrArg (fun F => F p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr h_product_ne_zero_2)
        (factor_positive cls a b f).ne')
      have e2 := congrArg (fun F => F p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr hB0)
        hg.ne')
      have eval_rename_sum_inr_eq_aeval_map := congrArg (fun F => F p) (Nat.factorization_gcd (Int.natAbs_ne_zero.mpr h_product_ne_zero_2)
        (Int.natAbs_ne_zero.mpr hb))
      have h_nat_abs_product : (quotient_by_class cls a b f).natAbs * class_product cls a b f = (a f).natAbs := by
        rw [← h_product_bound, Int.natAbs_mul, Int.natAbs_natCast]
      have h_polarization : (reduce_b_x cls a b f).natAbs * gcd_quotient_b cls a b f = b.natAbs := by
        have h := congrArg Int.natAbs hB
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
      have hgn : gcd_quotient_b cls a b f = Nat.gcd (quotient_by_class cls a b f).natAbs b.natAbs := rfl
      simp only [Finsupp.add_apply, Finsupp.inf_apply] at e1 e2 eval_rename_sum_inr_eq_aeval_map
      rw [h_nat_abs_product] at e1
      rw [h_polarization] at e2
      rw [← hgn] at eval_rename_sum_inr_eq_aeval_map
      have bounded_rational_projection_from_linear_map := hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr hB0) h_not_in_ball
      have bounded_height_and_index_main_implication : min ((quotient_by_class cls a b f).natAbs.factorization p) (b.natAbs.factorization p) =
          (gcd_quotient_b cls a b f).factorization p := eval_rename_sum_inr_eq_aeval_map.symm
      omega
    · exact hd ⟨p, hp⟩ (by rw [hc]; exact Int.ofNat_dvd_left.mpr hpd)
  obtain ⟨hbz, h_last_bound, l_ne_one, h_mu_bound_2⟩ := bezout_properties (mul_ne_zero hB0 bilinear_form_action_on_basis) hu hcop
  have hua : |(class_product cls a b f : ℤ)| ≤ |a f| := divisor_abs_bound h_dvd_a_f ha
  rw [abs_of_pos hu'] at hua
  refine ⟨hu', heq, by linear_combination hbz, monotone_of_abs_le (by rw [abs_of_pos hu']; exact hua),
    monotone_of_abs_le (divisor_abs_bound ⟨gcd_quotient_b cls a b f * class_product cls a b f, by linear_combination -h_product_bound - (class_product cls a b f : ℤ) * hA⟩ ha),
    monotone_of_abs_le (divisor_abs_bound ⟨gcd_quotient_b cls a b f, hB.symm⟩ hb),
    monotone_of_abs_le (by rw [abs_of_nonneg h_last_bound]; linarith), ?_⟩
  calc negation_vector (bezout_coeff_b_bezout_coefficients_and_padic_valuation (reduce_b_x cls a b f * d f) (class_product cls a b f))
      ≤ negation_vector (reduce_b_x cls a b f * d f) := monotone_of_abs_le h_mu_bound_2
    _ ≤ negation_vector (reduce_b_x cls a b f) + negation_vector (d f) := p_adic_mul_le_add _ _
    _ ≤ negation_vector b + negation_vector (d f) + 1 := by
        have := monotone_of_abs_le (divisor_abs_bound ⟨gcd_quotient_b cls a b f, hB.symm⟩ hb)
        linarith

theorem weight_kernel_upper_bound [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0) (q : Nat.Primes) :
    (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, ((class_product cls a b f).factorization q : ℝ) * Real.log (q : ℕ) := by
  haveI := Fact.mk q.prop
  have nonvanishing_log_representation : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.prop.one_lt.le)
  have boolean_component_weight : padicValRat q ((a (cls q) : ℚ) / b) =
      ((a (cls q)).natAbs.factorization q : ℤ) - (b.natAbs.factorization q : ℤ) := by
    rw [padicValRat.div (Int.cast_ne_zero.mpr (ha _)) (Int.cast_ne_zero.mpr hb), padicValRat.of_int,
      padicValRat.of_int, Nat.factorization_def _ q.prop, Nat.factorization_def _ q.prop]
    rfl
  calc (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)
      = (((a (cls q)).natAbs.factorization q : ℝ) - (b.natAbs.factorization q : ℝ)) *
          Real.log (q : ℕ) := by rw [boolean_component_weight]; push_cast; ring
    _ ≤ ((class_product cls a b (cls q)).factorization q : ℝ) * Real.log (q : ℕ) := by
        apply mul_le_mul_of_nonneg_right _ nonvanishing_log_representation
        rw [class_product_factorization, padic_val_cls_eq_factorization_diff]
        rcases le_total (b.natAbs.factorization q) ((a (cls q)).natAbs.factorization q) with h | h
        · rw [Nat.cast_sub h]
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]
          exact_mod_cast h
    _ ≤ ∑ f, ((class_product cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
        Finset.single_le_sum (f := fun f => ((class_product cls a b f).factorization q : ℝ) * Real.log (q : ℕ))
          (fun f _ => mul_nonneg (Nat.cast_nonneg _) nonvanishing_log_representation) (Finset.mem_univ _)

theorem sum_padic_val_log_le_height [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0) :
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, negation_vector (class_product cls a b f : ℤ) := by
  have hfin : ∀ f, (Function.support fun q : Nat.Primes =>
      ((class_product cls a b f).factorization q : ℝ) * Real.log (q : ℕ)).Finite :=
    fun f => (log_factorization_sum (factor_positive cls a b f).ne').1
  by_cases hT : (Function.support fun q : Nat.Primes =>
      (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)).Finite
  · have hR : (Function.support fun q : Nat.Primes =>
        ∑ f, ((class_product cls a b f).factorization q : ℝ) * Real.log (q : ℕ)).Finite := by
      refine (Set.finite_iUnion hfin).subset fun q hq => ?_
      by_contra h
      simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at h
      exact hq (Finset.sum_eq_zero fun f _ => h f)
    calc _ ≤ ∑ᶠ q : Nat.Primes, ∑ f, ((class_product cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_le_finsum hT hR (weight_kernel_upper_bound hb ha)
      _ = ∑ f, ∑ᶠ q : Nat.Primes, ((class_product cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_sum_comm _ _ fun f _ => hfin f
      _ = ∑ f, negation_vector (class_product cls a b f : ℤ) := Finset.sum_congr rfl fun f _ => by
          rw [(log_factorization_sum (factor_positive cls a b f).ne').2, v_eq_log_nat (factor_positive cls a b f)]
  · rw [finsum_of_infinite_support hT]
    exact Finset.sum_nonneg fun f _ => valuation_nonneg_witt_vector_weight_filtration _

theorem coprime_across_indices {f f' : φ} (h : f ≠ f') :
    IsCoprime (class_product cls a b f : ℤ) (class_product cls a b f' : ℤ) :=
  Nat.isCoprime_iff_coprime.mpr (Nat.coprime_of_dvd fun p hp h1 h2 =>
    h ((prime_factor_characterization hp h1).1.symm.trans (prime_factor_characterization hp h2).1))

end bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.bezout_coefficients_and_padic_valuation

open bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.bezout_coefficients_and_padic_valuation in
theorem bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.coprime_decomposition_bound : bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.cone_module_product_expansion := by
  intro φ _ cls a d b hb block_sign_matrix hd
  refine ⟨fun f => (class_product cls a b f : ℤ), reduce_a_x cls a b, reduce_b_x cls a b,
    fun f => bezout_coeff_a_bezout_coefficients_and_padic_valuation (reduce_b_x cls a b f * d f) (class_product cls a b f),
    fun f => bezout_coeff_b_bezout_coefficients_and_padic_valuation (reduce_b_x cls a b f * d f) (class_product cls a b f),
    fun f => spec d hb (block_sign_matrix f).1 (block_sign_matrix f).2 hd, fun f f' h => coprime_across_indices h,
    sum_padic_val_log_le_height hb fun f => (block_sign_matrix f).1⟩
