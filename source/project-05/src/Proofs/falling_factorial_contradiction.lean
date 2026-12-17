module
public import Proofs.log_factorial_padic_bounds
public import Proofs.prime_factor_bound
public import Proofs.padic_valuation_log_bound

@[expose] public section

namespace valuation_height_bounds_4

private theorem log_factorial_prod_bound (t : ℝ) (c : ℕ)
    (hc : ∀ a, a ≤ c → Real.log (a.factorial : ℝ) ≤ (padicValNat 2 a.factorial : ℝ) * t) :
    ∀ l : List ℕ, (∀ a ∈ l, a ≤ c) →
      Real.log ((l.map Nat.factorial).prod : ℝ) ≤ (padicValNat 2 (l.map Nat.factorial).prod : ℝ) * t
  | [], _ => by simp
  | a :: l, hl => by
    have ih := log_factorial_prod_bound t c hc l fun x hx => hl x (List.mem_cons_of_mem a hx)
    have ha := hc a (hl a List.mem_cons_self)
    have hQ : (l.map Nat.factorial).prod ≠ 0 := by simp [Nat.factorial_ne_zero]
    have hQ' : ((l.map Nat.factorial).prod : ℝ) ≠ 0 := by exact_mod_cast hQ
    have hA : (a.factorial : ℝ) ≠ 0 := by positivity
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [Real.log_mul hA hQ', padicValNat.mul (Nat.factorial_ne_zero a) hQ, Nat.cast_add]
    linarith

def large_n_threshold : ℕ := 2 * (2 ^ 11000 + 4) ^ 2 + 4 ^ 50

private theorem falling_factorial_factorization_contradiction (B : ℕ) (hB : ∀ b : ℕ, B ≤ b → ∀ a : ℕ, a ≤ b →
      Real.log (a.factorial : ℝ) ≤ (padicValNat 2 a.factorial : ℝ) * (Real.log b - 9 / 10))
    (n m b : ℕ) (l : List ℕ) (hn : 2 * (B + 4) ^ 2 + 4 ^ 50 ≤ n) (module_hom : 2 * m < n)
    (main_result_assembled_ultrametric_germ_davenport : b + m ≤ n) (nonvanishing_log_representation : 10 * Real.logb 2 n < m) (hl : ∀ a ∈ l, 2 ≤ a ∧ a ≤ b) (hbl : b ∈ l)
    (H_product_rule : (l.map Nat.factorial).prod = n.descFactorial m) : False := by
  have linear_le_tower := Real.log_two_gt_d9
  have h_log_two := Real.log_two_lt_d9
  have h_log_four : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h_valuation_nonneg : B + 4 ≤ n := by nlinarith [Nat.zero_le (4 ^ 50)]
  have hmn : m ≤ n := by lia
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by lia)
  set L := Real.log n with hessian_def
  have hL : 100 * Real.log 2 ≤ L := by
    have h4 : ((4 : ℕ) : ℝ) ^ 50 ≤ (n : ℝ) := by exact_mod_cast (show 4 ^ 50 ≤ n by lia)
    have := Real.log_le_log (by positivity) h4
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  set lam := L / Real.log 2 with is_homogeneous_2
  have h_log_house_bound_14 : Real.logb 2 n = lam := rfl
  rw [h_log_house_bound_14] at nonvanishing_log_representation
  have h_lam_nonneg : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
  have h_log_bound_26 : lam ≤ 3 / 2 * L := by
    rw [is_homogeneous_2, div_le_iff₀ (by linarith)]; nlinarith
  have hk : (Nat.log 2 n : ℝ) ≤ lam := by
    have h1 : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by lia)
    have := Real.log_le_log (by positivity) h1
    push_cast at this
    rw [Real.log_pow] at this
    rw [is_homogeneous_2, le_div_iff₀ (by linarith)]; linarith
  have hm0 : (0 : ℝ) < m := by linarith
  set P := n.descFactorial m with hP
  have hP0 : P ≠ 0 := by rw [hP, Ne, Nat.descFactorial_eq_zero_iff_lt]; lia
  set K := padicValNat 2 P with hK
  have h_val_equiv : K ≤ m + Nat.log 2 n := padic_val_desc_factorial_bound hmn
  have k_div_r_nonneg : (K : ℝ) ≤ m + lam := by
    have : (K : ℝ) ≤ m + Nat.log 2 n := by exact_mod_cast h_val_equiv
    linarith
  set c := max b (B + 4) with hc
  have h_nonvanishing_11 : B ≤ c := by omega
  have h_c_sq_bound : (4 : ℝ) ≤ c := by exact_mod_cast (show 4 ≤ c by omega)
  have derivation_valuation_transfer_from_hypotheses : (c : ℝ) ≤ n := by exact_mod_cast (show c ≤ n by omega)
  set t := Real.log c - 9 / 10 with ht
  have log_two_leq_log_c : 2 * Real.log 2 ≤ Real.log c := by
    rw [← h_log_four]; exact Real.log_le_log (by norm_num) h_c_sq_bound
  have height_of_finite_family_nonneg : 0 ≤ t := by linarith
  have h_intro_27 : t ≤ L - 9 / 10 := by
    have := Real.log_le_log (by linarith) derivation_valuation_transfer_from_hypotheses
    linarith
  have bound_monotone_exponent : Real.log (P : ℝ) ≤ K * t := by
    have := log_factorial_prod_bound t c (fun a ha => hB c h_nonvanishing_11 a ha) l
      (fun a ha => le_trans (hl a ha).2 (le_max_left _ _))
    rwa [H_product_rule] at this
  have ideal_restriction_norm_bound : m * (L - Real.log 2) ≤ Real.log (P : ℝ) := by
    have h1 : ((n + 1 - m) ^ m : ℕ) ≤ P := Nat.pow_sub_le_descFactorial n m
    have h_coeff_eq_11 : ((n + 1 - m : ℕ) : ℝ) ^ m ≤ (P : ℝ) := by exact_mod_cast h1
    have h2 : (n : ℝ) / 2 ≤ ((n + 1 - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by lia)]; push_cast
      have : (2 * m : ℝ) < n := by exact_mod_cast module_hom
      linarith
    have h3 : ((n : ℝ) / 2) ^ m ≤ (P : ℝ) := le_trans (pow_le_pow_left₀ (by positivity) h2 m) h_coeff_eq_11
    have := Real.log_le_log (by positivity) h3
    rwa [Real.log_pow, Real.log_div quadratic_form_real_part_nonnegativity.ne' (by norm_num)] at this
  have hE : m * (L - Real.log 2) ≤ (m + lam) * t :=
    le_trans ideal_restriction_norm_bound (le_trans bound_monotone_exponent (mul_le_mul_of_nonneg_right k_div_r_nonneg height_of_finite_family_nonneg))
  have hF : (m + lam) * t ≤ (m + lam) * (L - 9 / 10) := mul_le_mul_of_nonneg_left h_intro_27 (by linarith)
  have h_max_lt_chain : (m : ℝ) ≤ 5 * lam * L := by
    have h1 : m * (9 / 10 - Real.log 2) ≤ lam * (L - 9 / 10) := by nlinarith
    have h2 : lam * (L - 9 / 10) ≤ lam * L := by nlinarith
    nlinarith
  have hG : L - Real.log 2 ≤ 11 / 10 * t := by
    have h1 : (m + lam) * t ≤ (11 / 10 * m) * t := mul_le_mul_of_nonneg_right (by linarith) height_of_finite_family_nonneg
    have h2 : (m : ℝ) * (L - Real.log 2) ≤ m * (11 / 10 * t) := by nlinarith
    exact le_of_mul_le_mul_left h2 hm0
  rcases lt_or_ge b (B + 4) with h_bounded_height_3n | h_bounded_height_3n
  ·
    have sum_height_bound : c = B + 4 := by omega
    have hnB : ((2 * (B + 4) ^ 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2 * (B + 4) ^ 2 ≤ n by lia)
    have := Real.log_le_log (by positivity) hnB
    push_cast at this
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    rw [sum_height_bound] at log_two_leq_log_c ht
    push_cast at this log_two_leq_log_c ht
    linarith
  ·
    have hcb : c = b := by omega
    rw [hcb] at ht log_two_leq_log_c
    have corollary_Q : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hdvd : b.factorial ∣ P := by
      rw [← H_product_rule]; exact List.dvd_prod (List.mem_map.2 ⟨b, hbl, rfl⟩)
    have hvb : padicValNat 2 b.factorial ≤ K :=
      (padicValNat_dvd_iff_le hP0).1 (((padicValNat_dvd_iff_le (Nat.factorial_ne_zero b)).2 le_rfl).trans hdvd)
    have hlb : Nat.log 2 b ≤ Nat.log 2 n := Nat.log_mono_right (by lia)
    have h_b_le_n : b ≤ m + 2 * Nat.log 2 n + 1 := by
      have := factorial_padic_log_bound b
      lia
    have h_ceil_bound_3 : (b : ℝ) ≤ m + 2 * Nat.log 2 n + 1 := by exact_mod_cast h_b_le_n
    have complexification_tensor_lift : 1 ≤ L := by linarith
    have h_lift_mem_span : lam * L ≤ 3 / 2 * L * L := mul_le_mul_of_nonneg_right h_log_bound_26 (by linarith)
    have h_support_finite_8 : (m : ℝ) ≤ 5 * (lam * L) := by linarith
    have h_reg_cond : L ≤ L * L := le_mul_of_one_le_right (by linarith) complexification_tensor_lift
    have growth_bound_result : (b : ℝ) ≤ 12 * L ^ 2 := by rw [sq]; linarith
    obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt L := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg L
    have hsL : s ^ 2 = L := hs ▸ Real.sq_sqrt (by linarith)
    have h_iterate_lower_bound_2 : 8 ≤ s := by
      by_contra hlt
      have z_sub_x_ne_zero : s * s < 8 * 8 := mul_self_lt_mul_self hs0 (lt_of_not_ge hlt)
      rw [sq] at hsL
      linarith
    have h_logb_mul_log : Real.log b ≤ Real.log 12 + 4 * Real.log s := by
      have h1 : (b : ℝ) ≤ 12 * s ^ 4 := by
        have : s ^ 4 = L ^ 2 := by rw [← hsL]; ring
        rw [this]; exact growth_bound_result
      have := Real.log_le_log corollary_Q h1
      rwa [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    have h12 : Real.log 12 ≤ 11 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12 by norm_num); linarith
    have hls : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hss : 8 * s ≤ s * s := mul_le_mul_of_nonneg_right h_iterate_lower_bound_2 hs0
    have h_sq_eq_l : s * s = L := by rw [← hsL, sq]
    linarith

theorem falling_factorial_factorization_impossible (n m b : ℕ) (l : List ℕ) (hn : large_n_threshold ≤ n) (module_hom : 2 * m < n)
    (main_result_assembled_ultrametric_germ_davenport : b + m ≤ n) (nonvanishing_log_representation : 10 * Real.logb 2 n < m) (hl : ∀ a ∈ l, 2 ≤ a ∧ a ≤ b) (hbl : b ∈ l)
    (H_product_rule : (l.map Nat.factorial).prod = n.descFactorial m) : False := by
  exact falling_factorial_factorization_contradiction (2 ^ 11000) (fun _ hc _ ha => log_factorial_le_padic_val_log_large hc ha) n m b l hn module_hom main_result_assembled_ultrametric_germ_davenport nonvanishing_log_representation
    hl hbl H_product_rule

end valuation_height_bounds_4
