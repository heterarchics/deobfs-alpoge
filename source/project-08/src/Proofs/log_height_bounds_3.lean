module
public import Proofs.torsion_point_height_bounds
public import Proofs.iterated_power_height_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds NumberField Real Module Height

private theorem log_height_two_bound (F : Type) [Field F] [NumberField F] :
    logHeight₁ (2 : F) ≤ finrank ℚ F * log 2 := by
  have h := logHeight₁_add_le (1 : F) 1
  rw [totalWeight_eq_finrank, one_add_one_eq_two] at h
  simpa using h

private theorem log_height_three_bound (F : Type) [Field F] [NumberField F] :
    logHeight₁ (3 : F) ≤ 2 * (finrank ℚ F * log 2) := by
  have h := logHeight₁_add_le (2 : F) 1
  rw [totalWeight_eq_finrank, show (2 : F) + 1 = 3 by norm_num] at h
  have h2 := log_height_two_bound F
  simp only [logHeight₁_one, add_zero] at h
  linarith

private theorem log_height_1728_bound_valuation_height_bounds_5_3 (F : Type) [Field F] [NumberField F] :
    logHeight₁ (1728 : F) ≤ 12 * (finrank ℚ F * log 2) := by
  have h := logHeight₁_mul_le ((2 : F) ^ 6) ((3 : F) ^ 3)
  rw [show (2 : F) ^ 6 * 3 ^ 3 = 1728 by norm_num, logHeight₁_pow, logHeight₁_pow] at h
  have h2 := log_height_two_bound F
  have h3 := log_height_three_bound F
  push_cast at h
  linarith

private theorem height_shift_by_1728_bound {F : Type} [Field F] [NumberField F] (x : F) :
    ht x ≤ ht (x / 1728) + 9 := by
  have kernel_nonzero : (1728 : F) ≠ 0 := by norm_num
  have h := logHeight₁_mul_le (x / 1728) 1728
  rw [div_mul_cancel₀ x kernel_nonzero] at h
  have h1 := log_height_1728_bound_valuation_height_bounds_5_3 F
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hl := Real.log_two_lt_d9
  unfold ht
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  nlinarith

private theorem height_of_small_quotient_bound {F : Type} [Field F] [NumberField F] (x : F)
    (hx : x / 1728 = 0 ∨ x / 1728 = 1) : ht x ≤ 9 := by
  have h := height_shift_by_1728_bound x
  rcases hx with hx | hx <;> rw [hx] at h <;> simpa [ht] using h

private theorem log_bound_to_explicit (c γ : ℕ) (x : ℝ) (hx : 1 ≤ x)
    (h : x ≤ c * 2 ^ γ * log x ^ (21 * γ)) :
    x ≤ ((c : ℝ) * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 := by
  rcases Nat.eq_zero_or_pos γ with hγ | hγ
  · subst hγ
    simp only [pow_zero, mul_one, Nat.mul_zero] at h ⊢
    nlinarith
  have hn : (0 : ℝ) < 42 * γ := by positivity
  have h_log_nonneg_9 : 0 ≤ log x := Real.log_nonneg hx
  have nonvanishing_log_representation : log x ≤ 42 * γ * x ^ (1 / (42 * γ : ℝ)) := by
    have := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x)
      (by positivity : (0 : ℝ) < 1 / (42 * γ))
    rwa [div_div_eq_mul_div, div_one, mul_comm] at this
  have monic_root_height_bound : (x ^ (1 / (42 * γ : ℝ))) ^ (21 * γ) = √x := by
    rw [← Real.rpow_mul_natCast (by linarith), Real.sqrt_eq_rpow]
    congr 1
    push_cast
    field_simp
    ring
  have house_pow_le_pow_house : log x ^ (21 * γ) ≤ (42 * γ : ℝ) ^ (21 * γ) * √x := by
    calc log x ^ (21 * γ) ≤ (42 * γ * x ^ (1 / (42 * γ : ℝ))) ^ (21 * γ) := by gcongr
      _ = (42 * γ : ℝ) ^ (21 * γ) * √x := by rw [mul_pow, monic_root_height_bound]
  set K : ℝ := c * 2 ^ γ * (42 * γ) ^ (21 * γ) with hK
  have hxK : x ≤ K * √x := by
    calc x ≤ c * 2 ^ γ * log x ^ (21 * γ) := h
      _ ≤ c * 2 ^ γ * ((42 * γ : ℝ) ^ (21 * γ) * √x) := by gcongr
      _ = K * √x := by rw [hK]; ring
  have hs : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  have hsq : √x * √x = x := Real.mul_self_sqrt (by linarith)
  have hsK : √x ≤ K := by nlinarith
  calc x = √x ^ 2 := by rw [sq, hsq]
    _ ≤ K ^ 2 := by gcongr


private theorem prime_bound_via_curve_data (hS : height_bound_statement_valuation_height_bounds_5) (c γ d : ℕ) (A : ℝ)
    (hE : prime_polynomial_bound_statement c γ) (hA : extended_graph_type d (1 / 100) A) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0) (h_span_insert : cm_by_integer_multiplication W)
    (hp : p.Prime) (hT : security_parameter_bound ≤ p) (factorial_smul_divided_power : 720 * finrank ℚ F < p)
    (h_det_norm_lower_bound : ¬ galois_equivariant_torsion_embedding W p) :
    (p : ℝ) ≤ ((c : ℝ) * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
      c * (2 * (d + 100 * |A| * (1 + log |(discr F : ℝ)|))) ^ γ := by
  obtain ⟨B, b_def⟩ : ∃ B : ℝ, |A| * (1 + log |(discr F : ℝ)|) = B := ⟨_, rfl⟩
  have hD : 0 ≤ log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hB0 : 0 ≤ B := by rw [← b_def]; positivity
  have hAB : A * (1 + log |(discr F : ℝ)|) ≤ B := by
    rw [← b_def]; exact mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  rw [mul_assoc 100 |A|, b_def]
  have hK0 : 0 ≤ ((c : ℝ) * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 := sq_nonneg _
  have l_pos : 0 ≤ (c : ℝ) * (2 * (d + 100 * B)) ^ γ := by positivity
  have local_smoothness := hS F W p hΔ hp hT factorial_smul_divided_power h_det_norm_lower_bound
  clear hT hS
  have hF : 0 < finrank ℚ F := Module.finrank_pos
  have h_p_ge_eight : (8 : ℝ) ≤ p := by exact_mod_cast (by omega : 8 ≤ p)
  have hL : 2 ≤ log p := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have he := Real.exp_one_lt_d9
    have he0 := Real.exp_pos 1
    calc exp 2 = exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 2 := by gcongr
      _ ≤ 8 := by norm_num
      _ ≤ p := h_p_ge_eight
  have analytic_coord_subalg : 16 ≤ log p ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hL 4]
  have h_linear_le_power : 2 ^ 17 * log p ^ 4 ≤ log p ^ 21 := by
    rw [show log p ^ 21 = log p ^ 17 * log p ^ 4 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hL 17) (by positivity)
  have hh : ht (j_invariant_variant W) ≤ log p ^ 21 + 100 * B := by
    rcases local_smoothness with h | h
    · linarith
    · by_cases hx : j_invariant_variant W / 1728 = 0 ∨ j_invariant_variant W / 1728 = 1
      · have := height_of_small_quotient_bound (j_invariant_variant W) hx
        linarith
      · push Not at hx
        have h_extra_19 := hA F hd (j_invariant_variant W / 1728) hx.1 hx.2
        have log_height_division_bound := height_shift_by_1728_bound (j_invariant_variant W)
        linarith
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ ht (j_invariant_variant W) := div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have term_wamftv := hE F W p hΔ h_span_insert hp h_det_norm_lower_bound
  rw [hd] at term_wamftv
  have hsum : (d : ℝ) + ht (j_invariant_variant W) ≤ 2 * max ((d : ℝ) + 100 * B) (log p ^ 21) := by
    linarith [le_max_left ((d : ℝ) + 100 * B) (log p ^ 21),
      le_max_right ((d : ℝ) + 100 * B) (log p ^ 21)]
  have house_pow_le_pow_house : (p : ℝ) ≤ c * (2 * max ((d : ℝ) + 100 * B) (log p ^ 21)) ^ γ :=
    term_wamftv.trans (by gcongr)
  rcases le_total (log p ^ 21) ((d : ℝ) + 100 * B) with hMN | hMN
  · rw [max_eq_left hMN] at house_pow_le_pow_house
    linarith
  · rw [max_eq_right hMN, mul_pow, ← pow_mul, mul_comm 21 γ] at house_pow_le_pow_house
    have h2 : (p : ℝ) ≤ c * 2 ^ γ * log p ^ (21 * γ) := by rw [mul_comm 21 γ]; linarith
    have := log_bound_to_explicit c γ p (by linarith) h2
    linarith

private theorem tower_exponent_bound_at_least_twenty : 20 ≤ tower_exponent_bound_valuation_height_bounds_5_2 := by
  have h : galois_torsion_height.tower_double_exp_valuation_height_bounds_5 3 ≤ tower_exponent_bound_valuation_height_bounds_5_2 := by
    rw [galois_torsion_height.tower_exponent_bound_equals_iterated_power_two_2170]
    exact galois_torsion_height.tower_degree_monotone (by norm_num)
  have h3 : galois_torsion_height.tower_double_exp_valuation_height_bounds_5 3 = 256 := by norm_num [galois_torsion_height.tower_double_exp_valuation_height_bounds_5]
  rw [h3] at h
  exact le_trans (by norm_num) h

private theorem log_le_nat_log_two_plus_one (n : ℕ) (hn : 1 ≤ n) : log n ≤ Nat.log 2 n + 1 := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : log n < (Nat.log 2 n + 1 : ℕ) * log 2 := by
    rw [← Real.log_pow]
    exact Real.log_lt_log quadratic_form_real_part_nonnegativity (by exact_mod_cast hlt)
  have linear_le_tower := Real.log_two_lt_d9
  have h_last_bound : 0 < log 2 := Real.log_pos (by norm_num)
  push_cast at h1
  have : ((Nat.log 2 n : ℝ) + 1) * log 2 ≤ (Nat.log 2 n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ Nat.log 2 n + 1 := by positivity
    nlinarith
  linarith

private theorem polynomial_dominance_inequality (c γ d A D : ℕ) (hc : 360 ≤ c) (hγ : 1 ≤ γ) :
    720 * d ≤ c * (2 * (d + 100 * A * (2 + Nat.log 2 D))) ^ γ := by
  set x := 2 * (d + 100 * A * (2 + Nat.log 2 D))
  have hx : 2 * d ≤ x := by omega
  rcases Nat.eq_zero_or_pos x with h0 | hpos
  · have : d = 0 := by omega
    simp [this]
  have h_sep_property : x ≤ x ^ γ := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ γ := Nat.pow_le_pow_right hpos hγ
  calc 720 * d = 360 * (2 * d) := by ring
    _ ≤ c * x ^ γ := Nat.mul_le_mul hc (hx.trans h_sep_property)

private theorem prime_bound_unified (hS : height_bound_statement_valuation_height_bounds_5) (c γ : ℕ)
    (A : ℕ → ℕ) (hc : 360 ≤ c) (hγ : 1 ≤ γ) (hE : prime_polynomial_bound_statement c γ)
    (hA : ∀ d, extended_graph_type d (1 / 100) (A d)) (F : Type) [Field F] [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0) (h_span_insert : cm_by_integer_multiplication W) (hp : p.Prime)
    (h_det_norm_lower_bound : ¬ galois_equivariant_torsion_embedding W p) :
    p ≤ explicit_bound_formula_valuation_height_bounds_5_2 c γ (finrank ℚ F) (A (finrank ℚ F)) (discr F).natAbs := by
  set d := finrank ℚ F with hd
  set D := (discr F).natAbs with hd_def
  have hlast := polynomial_dominance_inequality c γ d (A d) D hc hγ
  have h_case : security_parameter_bound ≤ tower_exponent_bound_valuation_height_bounds_5_2 := galois_torsion_height.le_galois_torsion_height
  unfold explicit_bound_formula_valuation_height_bounds_5_2
  generalize tower_exponent_bound_valuation_height_bounds_5_2 = T at h_case ⊢
  by_cases h_vanishing_graded : security_parameter_bound ≤ p ∧ 720 * d < p
  swap
  · rw [not_and_or] at h_vanishing_graded
    rcases h_vanishing_graded with h | h
    · omega
    · push Not at h
      omega
  obtain ⟨hT, factorial_smul_divided_power⟩ := h_vanishing_graded
  have finrank_eq_2 := prime_bound_via_curve_data hS c γ d (A d) hE (hA d) F hd.symm W p hΔ h_span_insert hp hT factorial_smul_divided_power h_det_norm_lower_bound
  clear hT h_case
  have hD1 : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr (by simpa [hd_def] using discr_ne_zero F)
  have h_one_le_abs_discr : |(discr F : ℝ)| = (D : ℝ) := by
    rw [hd_def, Nat.cast_natAbs, Int.cast_abs]
  have nonvanishing_log_representation := log_le_nat_log_two_plus_one D hD1
  rw [h_one_le_abs_discr, abs_of_nonneg (Nat.cast_nonneg _)] at finrank_eq_2
  have hmono : (c : ℝ) * (2 * (d + 100 * (A d : ℝ) * (1 + log D))) ^ γ ≤
      c * (2 * (d + 100 * (A d : ℝ) * (2 + Nat.log 2 D))) ^ γ := by
    have h1 : 0 ≤ 1 + log (D : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hD1))
    gcongr _ * (2 * (_ + _ * ?_)) ^ _
    linarith
  have hcast : (p : ℝ) ≤ ((T + 120 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
      c * (2 * (d + 100 * A d * (2 + Nat.log 2 D))) ^ γ : ℕ) : ℝ) := by
    push_cast
    have : (0 : ℝ) ≤ T + 120 * d + 1 := by positivity
    linarith
  exact_mod_cast hcast

public theorem auxiliary_convergence_statement_holds : auxiliary_convergence_statement := by
  intro hS h_normalization c γ A hc hγ hE hA
  have log_bound : effective_bound_property (fun d D => explicit_bound_formula_valuation_height_bounds_5_2 c γ d (A d) D) := by
    intro F _ _ W p hΔ h_span_insert hp hlt hdisc
    have h_pow_le_pow_7 : 20 ≤ p := by
      have : 20 ≤ explicit_bound_formula_valuation_height_bounds_5_2 c γ (finrank ℚ F) (A (finrank ℚ F)) (discr F).natAbs := by
        have h3 := tower_exponent_bound_at_least_twenty
        unfold explicit_bound_formula_valuation_height_bounds_5_2
        generalize tower_exponent_bound_valuation_height_bounds_5_2 = T at h3 ⊢
        omega
      exact le_of_lt (lt_of_le_of_lt this hlt)
    refine h_normalization F W p hΔ hp h_pow_le_pow_7 hdisc ?_
    by_contra h_det_norm_lower_bound
    have := prime_bound_unified hS c γ A hc hγ hE hA F W p hΔ h_span_insert hp h_det_norm_lower_bound
    exact absurd hlt (not_lt.mpr this)
  refine ⟨log_bound, ?_⟩
  intro W p hΔ h_span_insert hp hlt
  have hd : finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hD : (discr ℚ).natAbs = 1 := by rw [discr_rat]; rfl
  refine log_bound ℚ W p hΔ h_span_insert hp (by simpa [hd, hD] using hlt) ?_
  rw [discr_rat]
  intro h
  have := Int.eq_one_of_dvd_one (by positivity) h
  exact hp.one_lt.ne' (by exact_mod_cast this)

end valuation_height_bounds_4
