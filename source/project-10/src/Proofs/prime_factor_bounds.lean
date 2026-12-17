module
public import Proofs.l_function_height_bounds_2
public import Proofs.l_function_coefficient_bound
public import Proofs.weierstrass_height_bound_2
public import Proofs.frobenius_trace_bounds
public import Proofs.curve_variable_change
public import Proofs.l_function_height_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma central_binom_prime_factor_bound {n M : ℕ} (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ≤ 2 * n → p ∣ M) (hM : M ≠ 0) :
    n.centralBinom ≤ (2 * n) ^ M.primeFactors.card := by
  set C := n.centralBinom with hC
  have valuation_compat_2 : C ≠ 0 := (Nat.centralBinom_pos n).ne'
  have hsub : C.primeFactors ⊆ M.primeFactors := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h_map_algebra := Nat.dvd_of_mem_primeFactors hp
    have hfac : C ∣ (2 * n).factorial := by
      rw [hC, Nat.centralBinom_eq_two_mul_choose,
        ← Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega), mul_assoc]
      exact Dvd.intro _ rfl
    have hle : p ≤ 2 * n := (hpp.dvd_factorial).1 (h_map_algebra.trans hfac)
    exact Nat.mem_primeFactors.2 ⟨hpp, h p hpp hle, hM⟩
  have H_product_rule : C = ∏ p ∈ C.primeFactors, p ^ C.factorization p :=
    (Nat.prod_factorization_pow_eq_self valuation_compat_2).symm
  have hbound : ∀ p ∈ C.primeFactors, p ^ C.factorization p ≤ 2 * n := by
    intro p _
    rw [hC, Nat.centralBinom_eq_two_mul_choose]
    exact Nat.pow_factorization_choose_le (by omega)
  calc C = ∏ p ∈ C.primeFactors, p ^ C.factorization p := H_product_rule
    _ ≤ (2 * n) ^ C.primeFactors.card := Finset.prod_le_pow_card _ _ _ hbound
    _ ≤ (2 * n) ^ M.primeFactors.card :=
        Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)

private lemma exists_small_prime_not_dividing (M : ℕ) (hM : M ≠ 0) :
    ∃ l : ℕ, l.Prime ∧ ¬ l ∣ M ∧ l ≤ 32 * (M.primeFactors.card + 1) ^ 2 := by
  set k := M.primeFactors.card with hk
  by_contra hcon
  push Not at hcon
  set n := 16 * (k + 1) ^ 2 with hn
  have quadratic_form_real_part_nonnegativity : 0 < n := by positivity
  have cubic_diophantine_bound_for_helper_fn : ∀ p : ℕ, p.Prime → p ≤ 2 * n → p ∣ M := by
    intro p hp hle
    by_contra hnd
    exact absurd (hcon p hp hnd) (by omega)
  have h1 := Nat.four_pow_le_two_mul_self_mul_centralBinom n quadratic_form_real_part_nonnegativity
  have h2 := central_binom_prime_factor_bound quadratic_form_real_part_nonnegativity cubic_diophantine_bound_for_helper_fn hM
  have h3 : 4 ^ n ≤ (2 * n) ^ (k + 1) := by
    calc 4 ^ n ≤ 2 * n * n.centralBinom := h1
      _ ≤ 2 * n * (2 * n) ^ k := Nat.mul_le_mul_left _ h2
      _ = (2 * n) ^ (k + 1) := by ring
  have transfer_prop_a : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have h2n : 2 * n ≤ 2 ^ (2 * k + 5) := by
    have : (k + 1) ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left transfer_prop_a 2
    calc 2 * n = 32 * (k + 1) ^ 2 := by rw [hn]; ring
      _ ≤ 32 * (2 ^ k) ^ 2 := Nat.mul_le_mul_left _ this
      _ = 2 ^ (2 * k + 5) := by ring
  have h4 : (2 * n) ^ (k + 1) ≤ 2 ^ ((2 * k + 5) * (k + 1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h2n _
  have h5 : 2 ^ ((2 * k + 5) * (k + 1)) < 4 ^ n := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    apply Nat.pow_lt_pow_right (by norm_num)
    rw [hn]
    nlinarith
  omega

private lemma prime_factors_card_log_bound_valuation_height_bounds_5_3 {M : ℕ} (hM : 1 ≤ M) :
    (M.primeFactors.card : ℝ) ≤ 2 * log M := by
  have house_pow_le_pow_house : 2 ^ M.primeFactors.card ≤ M := by
    calc 2 ^ M.primeFactors.card ≤ ∏ p ∈ M.primeFactors, p :=
          Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ M := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd M)
  have hR : (2 : ℝ) ^ M.primeFactors.card ≤ M := by exact_mod_cast house_pow_le_pow_house
  have nonvanishing_log_representation := Real.log_le_log (by positivity) hR
  rw [Real.log_pow] at nonvanishing_log_representation
  have linear_le_tower : (1 / 2 : ℝ) < log 2 := by have := Real.log_two_gt_d9; linarith
  have transition_matrix_existence : (0 : ℝ) ≤ M.primeFactors.card := Nat.cast_nonneg _
  nlinarith

private lemma exists_small_prime_not_dividing_real {M : ℕ} (hM : 1 ≤ M) :
    ∃ l : ℕ, l.Prime ∧ ¬ l ∣ M ∧ (l : ℝ) ≤ 128 * (1 + log M) ^ 2 := by
  obtain ⟨l, hl, w_bound, hle⟩ := exists_small_prime_not_dividing M (by omega)
  refine ⟨l, hl, w_bound, ?_⟩
  have hk := prime_factors_card_log_bound_valuation_height_bounds_5_3 hM
  have nonvanishing_log_representation : 0 ≤ log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have h_cast_le : (l : ℝ) ≤ 32 * ((M.primeFactors.card : ℝ) + 1) ^ 2 := by exact_mod_cast hle
  have from_membership : (M.primeFactors.card : ℝ) + 1 ≤ 2 * (1 + log M) := by linarith
  have transition_matrix_existence : (0 : ℝ) ≤ (M.primeFactors.card : ℝ) + 1 := by positivity
  nlinarith [pow_le_pow_left₀ transition_matrix_existence from_membership 2]

private lemma quadratic_bound_interval {l : ℕ} (hl : 2 ≤ l) {a : ℤ} (h : a ^ 2 ≤ 4 * l) :
    0 < (l : ℤ) + 1 - a ∧ (l : ℤ) + 1 - a ≤ 3 * l := by
  have hl' : (2 : ℤ) ≤ l := by exact_mod_cast hl
  constructor
  · by_contra hc
    nlinarith
  · by_contra hc
    nlinarith

private lemma prime_div_disc_divides_conductor {W : WeierstrassCurve ℤ} {l : ℕ} (hl : l.Prime)
    (hΔ : W.Δ ≠ 0) (h : (l : ℤ) ∣ W.Δ) : l ∣ curve_radical_bound W := by
  have hmem : l ∈ W.Δ.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hl, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hΔ⟩
  unfold curve_radical_bound discriminant_radical_bound_valuation_height_bounds_5
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
  split_ifs
  · exact dvd_pow_self l two_ne_zero
  · exact dvd_rfl

private lemma divisor_count_le_two_sqrt_n (n : ℕ) :
    (n.divisors.card : ℝ) ≤ 2 * √(n : ℝ) := by
  have hsub : n.divisors ⊆ Finset.Icc 1 n.sqrt ∪ (Finset.Icc 1 n.sqrt).image (n / ·) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨⟨e, he⟩, hn⟩ := hd
    have moller_character_formula : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simpa using he))
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simpa using he))
    rcases Nat.le_sqrt_of_eq_mul he with h | h
    · exact Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨moller_character_formula, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, Finset.mem_Icc.2 ⟨he0, h⟩, ?_⟩)
      rw [he, Nat.mul_div_cancel _ he0]
  have hcard : n.divisors.card ≤ 2 * n.sqrt := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_image_le (s := Finset.Icc 1 n.sqrt) (f := (n / ·))
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at h1 h2
    omega
  calc (n.divisors.card : ℝ) ≤ ((2 * n.sqrt : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * √(n : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num)

private lemma ls_series_term_bound (a : ℕ → ℤ) (ha : divisor_bound_coefficients a) {s : ℂ}
    (hs : 4 ≤ s.re) (n : ℕ) :
    ‖LSeries.term (fun n => (a n : ℂ)) s n‖ ≤ 2 / ((n : ℝ) ^ 3) := by
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · subst hn; simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by linarith
    have h1 : ‖(a n : ℂ)‖ ≤ 2 * n := by
      rw [Complex.norm_intCast]
      calc |(a n : ℝ)| ≤ n.divisors.card * √(n : ℝ) := ha n
        _ ≤ 2 * √(n : ℝ) * √(n : ℝ) := by
          gcongr; exact divisor_count_le_two_sqrt_n   n
        _ = 2 * n := by rw [mul_assoc, Real.mul_self_sqrt quadratic_form_real_part_nonnegativity.le]
    have h2 : (n : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hn1 hs
    have h3 : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ (4 : ℕ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ‖(a n : ℂ)‖ * (n : ℝ) ^ 3 ≤ 2 * n * n ^ 3 := by gcongr
      _ = 2 * (n : ℝ) ^ (4 : ℝ) := by rw [h3]; ring
      _ ≤ 2 * (n : ℝ) ^ s.re := by gcongr

private lemma sum_two_over_n_cubed_le_half : ∑' n : ℕ, 2 / (((n : ℝ) + 2) ^ 3) ≤ 1 / 2 := by
  have key : ∀ N : ℕ, ∑ i ∈ Finset.range N, 2 / (((i : ℝ) + 2) ^ 3) ≤
      1 / 2 - 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hx : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have he : 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) - 1 / (((N : ℝ) + 2) * ((N : ℝ) + 3)) =
          2 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        field_simp; ring
      have hb : 2 / (((N : ℝ) + 2) ^ 3) ≤ 2 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith
      have hc : 1 / ((((N + 1 : ℕ) : ℝ) + 1) * (((N + 1 : ℕ) : ℝ) + 2)) =
          1 / (((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        push_cast; ring_nf
      rw [hc]
      linarith
  exact Real.tsum_le_of_sum_range_le (fun n => by positivity)
    fun N => (key N).trans (sub_le_self _ (by positivity))

private lemma G_minus_one_bound (a : ℕ → ℤ) (G : ℂ → ℂ) (h1 : a 1 = 1) (ha : divisor_bound_coefficients a)
    (hG : analytic_continuation_of_lseries a G) (s : ℂ) (hs : 4 ≤ s.re) : ‖G s - 1‖ ≤ 1 / 2 := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℂ, T = LSeries.term (fun n => (a n : ℂ)) s := ⟨_, rfl⟩
  have hb : ∀ n : ℕ, ‖T (n + 2)‖ ≤ 2 / (((n : ℝ) + 2) ^ 3) := fun n => by
    have := ls_series_term_bound a ha hs (n + 2)
    rw [hT]; push_cast at this; exact this
  have hsum : Summable fun n : ℕ => 2 / (((n : ℝ) + 2) ^ 3) := by
    have h := (summable_nat_add_iff 2).2 ((Real.summable_one_div_nat_pow (p := 3)).2 (by norm_num))
    refine (h.mul_left 2).congr fun n => ?_
    push_cast; ring
  have h_mul_le_12 : Summable fun n => ‖T (n + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsum
  have hT' : Summable T := (summable_nat_add_iff 2).1 (Summable.of_norm h_mul_le_12)
  have h_q_2 : G s = 1 + ∑' n, T (n + 2) := by
    rw [hG.2 s (by linarith), LSeries, ← hT, ← hT'.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ, hT, h1]
  rw [h_q_2, add_sub_cancel_left]
  calc ‖∑' n, T (n + 2)‖ ≤ ∑' n, ‖T (n + 2)‖ := norm_tsum_le_tsum_norm h_mul_le_12
    _ ≤ ∑' n : ℕ, 2 / (((n : ℝ) + 2) ^ 3) := h_mul_le_12.tsum_le_tsum hb hsum
    _ ≤ 1 / 2 := sum_two_over_n_cubed_le_half

private lemma G_at_one_bounded_by_B (h_reverse : iterated_derivative_bound_valuation_height_bounds_5_4) (h_main_6 : vertical_strip_growth_bound)
    (h_l_zero_2 : derivative_bound_via_growth_valuation_height_bounds_5_3) {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ) (B : ℝ)
    (hM : 1 ≤ M) (hf : coeffs_match_qexpansion f a) (h1 : a 1 = 1) (ha : divisor_bound_coefficients a)
    (hG : analytic_continuation_of_lseries a G) (hB : derivative_bound_case f G 0 B) : ‖G 1‖ ≤ B := by
  have omega1_relation : (0 : ℝ) < M := by exact_mod_cast hM
  rcases hB with ⟨hF, rfl⟩ | ⟨hz, n, rfl⟩
  · have := h_reverse 0 M f a G hM hf ha hG hF
    rwa [iteratedDeriv_zero] at this
  · have := h_l_zero_2 0 n G (log M) (Real.log_nonneg (by exact_mod_cast hM)) hG.1 hz
      (G_minus_one_bound a G h1 ha hG) (fun s h0 h12 => h_main_6 M f a G hM hf ha hG s h0 h12)
    rwa [iteratedDeriv_zero, ← mul_one_div, ← Real.rpow_def_of_pos omega1_relation] at this

private lemma weierstrass_curve_period_pos {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) :
    0 < curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) := by
  unfold curve_invariant_max_norm
  by_contra hle
  push Not at hle
  have h4 : ‖(W.map (Int.castRingHom ℂ)).c₄‖ ^ 3 ≤ 0 := (le_max_left _ _).trans hle
  have reduction_coordinate_height_dichotomy : ‖(W.map (Int.castRingHom ℂ)).c₆‖ ^ 2 ≤ 0 := (le_max_right _ _).trans hle
  have h_a4_ne_zero : (W.map (Int.castRingHom ℂ)).c₄ = 0 := by
    have := pow_eq_zero_iff (n := 3) (by norm_num) |>.1
      (le_antisymm h4 (by positivity))
    exact norm_eq_zero.1 this
  have a6_ne_zero : (W.map (Int.castRingHom ℂ)).c₆ = 0 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      (le_antisymm reduction_coordinate_height_dichotomy (by positivity))
    exact norm_eq_zero.1 this
  have hrel := (W.map (Int.castRingHom ℂ)).c_relation
  rw [h_a4_ne_zero, a6_ne_zero, WeierstrassCurve.map_Δ] at hrel
  apply hΔ
  simp only [eq_intCast] at hrel
  norm_num at hrel
  exact_mod_cast hrel

theorem main_result_10 (h_reverse : iterated_derivative_bound_valuation_height_bounds_5_4) (h_main_6 : vertical_strip_growth_bound) (h_l_zero_2 : derivative_bound_via_growth_valuation_height_bounds_5_3) :
    rational_multiple_bound := by
  intro ε K hε hε' hK h_abc_inequality W L M f G B hW hG hB Ω sym_implies s hs wronskian_valuation_bounds_2
  obtain ⟨hΔ, exists_orthogonal_nilpotent_element, hL, hM, hf⟩ := hW
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction with ha
  have hE : hecke_recurrence W a := main_result_56 W hΔ exists_orthogonal_nilpotent_element
  have hR : divisor_bound_coefficients a := main_result_c_2 W a hE
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h_log_nonneg_2 : 0 ≤ log (M : ℝ) := Real.log_nonneg hM1
  obtain ⟨c, hc1, h_witness_41, next_witness⟩ := main_result_l_function_coefficient_existence W L M f a hΔ hL hM hE hf
  obtain ⟨l, ring_equiv_mul_div_identity, w_bound, h_kernel_2⟩ := exists_small_prime_not_dividing_real hM
  have hNM : curve_radical_bound W ∣ M := conductor_divides_level_valuation_height_bounds_5_2 W M f a hΔ hE hf
  have h_not_dvd_delta : ¬ (l : ℤ) ∣ W.Δ := fun h => w_bound (dvd_trans (prime_div_disc_divides_conductor ring_equiv_mul_div_identity hΔ h) hNM)
  obtain ⟨γ, hγ, gamma_factorization⟩ := cusp_form_evaluation_bound_result W M l f a G hM hE hf hG ring_equiv_mul_div_identity w_bound h_not_dvd_delta
  obtain ⟨h_t_pos, h_div_le_self_2⟩ := quadratic_bound_interval ring_equiv_mul_div_identity.two_le ((main_result_b W l ring_equiv_mul_div_identity).1 h_not_dvd_delta)
  set t : ℤ := (l : ℤ) + 1 - hasse_count W l with ht
  have hmem := next_witness γ hγ I
  rw [← gamma_factorization] at hmem
  have finrank_eq_2 : (((c : ℝ) * t * s * Ω : ℝ) : ℂ) ∈ L.lattice := by
    convert hmem using 1
    rw [hs]
    push_cast
    ring
  obtain ⟨k, hk⟩ := (sym_implies _).mp finrank_eq_2
  have h_omega_ne_zero : Ω ≠ 0 := by
    rintro rfl
    apply wronskian_valuation_bounds_2
    rw [hs]
    simp
  have h_k_le_d : (c : ℝ) * t * s = k := mul_right_cancel₀ h_omega_ne_zero (by rw [hk])
  set m : ℕ := c * t.toNat with hm
  have hmt : (m : ℤ) = c * t := by
    rw [hm]
    push_cast
    rw [Int.toNat_of_nonneg h_t_pos.le]
  have h_abs_m_eq : (m : ℝ) = c * t := by exact_mod_cast hmt
  have hm0 : 0 < m := by
    rw [hm]
    exact Nat.mul_pos (by omega) (by omega)
  have h_int_approx_bound : (m : ℚ) * s = k := by
    have : ((m : ℚ) : ℝ) * (s : ℝ) = ((k : ℚ) : ℝ) := by
      push_cast
      rw [h_abs_m_eq]
      exact h_k_le_d
    exact_mod_cast this
  have hnum : (m : ℤ) * s.num = k * s.den := by
    have h1 : (m : ℚ) * s.num = k * s.den := by
      rw [← Rat.mul_den_eq_num, ← mul_assoc, h_int_approx_bound]
    exact_mod_cast h1
  have hden : (s.den : ℤ) ∣ m := by
    have hcop : IsCoprime (s.den : ℤ) s.num := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      exact s.reduced
    exact hcop.dvd_of_dvd_mul_right ⟨k, by rw [hnum, mul_comm]⟩
  have den_le_m : (s.den : ℝ) ≤ m := by
    have := Int.le_of_dvd (by exact_mod_cast hm0) hden
    exact_mod_cast this
  have h_cast_le_2 : |(s.num : ℝ)| = |(s : ℝ)| * s.den := by
    have : ((s.num : ℚ) : ℝ) = (s : ℝ) * (s.den : ℝ) := by
      rw [← Rat.mul_den_eq_num]
      push_cast
      ring
    rw [show ((s.num : ℤ) : ℝ) = ((s.num : ℚ) : ℝ) by push_cast; rfl, this, abs_mul,
      Nat.abs_cast]
  have h_gap_strict : ‖G 1‖ = |(s : ℝ)| * |Ω| := by
    rw [hs, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have h_extra_4 : ‖G 1‖ ≤ B :=
    G_at_one_bounded_by_B h_reverse h_main_6 h_l_zero_2 f a G B hM hf hE.2.1 hR hG hB
  set S := curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) with h_s_def_3
  have hS0 : 0 < S := weierstrass_curve_period_pos hΔ
  have h_rho_short : S ^ (-(1 / 12 : ℝ)) ≤ |Ω| := by
    have h_det_bound : (Ω : ℂ) ∈ L.lattice := (sym_implies Ω).mpr ⟨1, by simp⟩
    have := lattice_norm_lower_bound_by_height_valuation_height_bounds_5_3 _ L hL (Ω : ℂ) h_det_bound (Complex.ofReal_ne_zero.mpr h_omega_ne_zero)
    rwa [Complex.norm_real, Real.norm_eq_abs] at this
  have hsize : S ^ (1 / 12 : ℝ) ≤ height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W) :=
    main_result_height_power_bound ε K hε hε' hK h_abc_inequality W hΔ exists_orthogonal_nilpotent_element
  have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W) * |Ω| := by
    have he : S ^ (1 / 12 : ℝ) * S ^ (-(1 / 12 : ℝ)) = 1 := by
      rw [← Real.rpow_add hS0]
      simp
    calc (1 : ℝ) = S ^ (1 / 12 : ℝ) * S ^ (-(1 / 12 : ℝ)) := he.symm
      _ ≤ height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W) * |Ω| :=
          mul_le_mul hsize h_rho_short (by positivity) ((Real.rpow_nonneg hS0.le _).trans hsize)
  have hsB : |(s : ℝ)| ≤ B * height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W) := by
    calc |(s : ℝ)| ≤ |(s : ℝ)| * (height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W) * |Ω|) :=
          le_mul_of_one_le_right (abs_nonneg _) house_one_le_one_house_function_and_theta_polynomials
      _ = ‖G 1‖ * height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W) := by rw [h_gap_strict]; ring
      _ ≤ B * height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W) := by
          have : 0 ≤ height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W) := by unfold height_bound_expression_valuation_height_bounds_5; positivity
          exact mul_le_mul_of_nonneg_right h_extra_4 this
  have h_log_two_nonneg : log (2 * (M : ℝ)) ≤ 1 + log M := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have := Real.log_two_lt_d9
    linarith
  have hmb : (m : ℝ) ≤ 10 ^ 9 * (1 + log M) ^ 3 := by
    have max_coefficient_norm : (t : ℝ) ≤ 3 * l := by exact_mod_cast h_div_le_self_2
    have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := by exact_mod_cast h_t_pos.le
    have hc : (c : ℝ) ≤ 200000 * (1 + log M) := by nlinarith
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have hX : (0 : ℝ) ≤ 1 + log M := by linarith
    rw [h_abs_m_eq]
    calc (c : ℝ) * t ≤ (200000 * (1 + log M)) * (3 * (128 * (1 + log M) ^ 2)) := by
          apply mul_le_mul hc (max_coefficient_norm.trans (by nlinarith)) height_of_finite_family_nonneg (by positivity)
      _ ≤ 10 ^ 9 * (1 + log M) ^ 3 := by nlinarith [pow_nonneg hX 3]
  have hBS : 0 ≤ B * height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W) := (abs_nonneg _).trans hsB
  calc |(s.num : ℝ)| = |(s : ℝ)| * s.den := h_cast_le_2
    _ ≤ (B * height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W)) * m :=
        mul_le_mul hsB den_le_m (Nat.cast_nonneg _) hBS
    _ ≤ (B * height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W)) * (10 ^ 9 * (1 + log M) ^ 3) :=
        mul_le_mul_of_nonneg_left hmb hBS
    _ = 10 ^ 9 * (1 + log M) ^ 3 * B * height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W) := by ring

end valuation_height_bounds_4
